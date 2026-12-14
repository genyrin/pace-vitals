import csv
import json
import math
import os
import random
import statistics
import subprocess
import threading
import time
from datetime import datetime
from dotenv import load_dotenv
from flask import Flask, Response, jsonify, redirect, render_template, request, session, stream_with_context, url_for
from supabase import Client, create_client

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
load_dotenv(os.path.join(BASE_DIR, ".env"))

try:
    from smbus2 import SMBus
    HARDWARE_AVAILABLE = True
except ImportError:
    HARDWARE_AVAILABLE = False
    print("[SIMULATION MODE] Linux I2C ('fcntl'/'smbus2') unavailable. Simulating MLX90614, MAX30102, and OMRON BLE.")

    class SMBus:
        """Mock SMBus for Windows testing of MLX90614 (Bus 3) and MAX30102 (Bus 1)."""
        def __init__(self, bus=1):
            self.bus = bus
            self.wr_ptr = 0
            self.rd_ptr = 0
            self.sample_idx = 0

        def __enter__(self):
            return self

        def __exit__(self, exc_type, exc_val, exc_tb):
            self.close()

        def close(self):
            pass

        def read_word_data(self, i2c_addr, register):
            if i2c_addr == 0x5A:
                if register == 0x06:  # Ambient temp (~26.5 °C)
                    temp_c = random.uniform(25.5, 27.5)
                else:  # Skin temp (~34.2 °C -> ~36.6 °C est. body with +2.4 offset)
                    temp_c = random.uniform(33.9, 34.6)
                return int((temp_c + 273.15) / 0.02)
            return 0

        def read_byte_data(self, i2c_addr, register):
            if i2c_addr == 0x57:
                if register == 0xFF:  # REG_PART_ID
                    return 0x15
                if register == 0x04:  # REG_FIFO_WR_PTR
                    self.wr_ptr = (self.wr_ptr + 2) % 32
                    return self.wr_ptr
                if register == 0x06:  # REG_FIFO_RD_PTR
                    return self.rd_ptr
                if register == 0x05:  # REG_OVF_COUNTER
                    return 0
            return 0

        def write_byte_data(self, i2c_addr, register, value):
            if i2c_addr == 0x57 and register in (0x04, 0x06):
                self.wr_ptr = value
                self.rd_ptr = value

        def read_i2c_block_data(self, i2c_addr, register, length):
            if i2c_addr == 0x57 and register == 0x07:
                self.rd_ptr = (self.rd_ptr + 1) % 32
                self.sample_idx += 1
                phase = (2 * math.pi * self.sample_idx) / 20.0  # ~75 BPM @ 25 Hz
                pulse = math.sin(phase)

                ir_val = int(85000 + 2500 * pulse)
                red_val = int(80000 + 1300 * pulse)  # ~98% SpO2

                return [
                    (red_val >> 16) & 0x03, (red_val >> 8) & 0xFF, red_val & 0xFF,
                    (ir_val >> 16) & 0x03, (ir_val >> 8) & 0xFF, ir_val & 0xFF,
                ]
            return [0] * length


app = Flask(__name__)
app.secret_key = os.environ.get("PACE_SECRET_KEY", "pace-kiosk-2026-secret-key")

# --- Supabase Configuration ---
SUPABASE_URL = os.environ.get("SUPABASE_URL")
SUPABASE_KEY = os.environ.get("SUPABASE_KEY")
if not SUPABASE_URL or not SUPABASE_KEY:
    raise RuntimeError("Missing SUPABASE_URL or SUPABASE_KEY in .env")

supabase: Client = create_client(SUPABASE_URL, SUPABASE_KEY)

# --- Hardware Configuration ---
MLX_I2C_BUS = 3
MAX_I2C_BUS = 1

MLX90614_ADDR = 0x5A
REG_AMBIENT_TEMP = 0x06
REG_OBJECT_TEMP = 0x07
SKIN_TO_CORE_OFFSET_C = 2.4

MAX30102_ADDR = 0x57
REG_FIFO_WR_PTR = 0x04
REG_OVF_COUNTER = 0x05
REG_FIFO_RD_PTR = 0x06
REG_FIFO_DATA = 0x07
REG_FIFO_CONFIG = 0x08
REG_MODE_CONFIG = 0x09
REG_SPO2_CONFIG = 0x0A
REG_LED1_PA = 0x0C
REG_LED2_PA = 0x0D
REG_PART_ID = 0xFF
FINGER_THRESHOLD = 50000

# --- OMRON HEM-7194T1-FLC Configuration ---
OMBLEPY_DIR = "/home/pace/omblepy"
OMRON_MAC = "D1:46:01:46:58:A0"
OMRON_DRIVER = "HEM-7380T"

if HARDWARE_AVAILABLE:
    CSV_LOG_PATH = "/home/pace/vitals_app/vitals_history.csv"
else:
    CSV_LOG_PATH = os.path.join(BASE_DIR, "vitals_history.csv")

# Shared live state projected to the frontend
state_lock = threading.Lock()
bp_sync_in_progress = False

latest_vitals = {
    "timestamp": "--",
    "ambient_c": None,
    "skin_c": None,
    "body_c": None,
    "temp_status": "Initializing...",
    "bpm": None,
    "spo2": None,
    "pulse_status": "Initializing...",
    "omron_sys": None,
    "omron_dia": None,
    "omron_bpm": None,
    "omron_mov": None,
    "bp_status": "Ready (Press BT on cuff, then click Sync)",
    "bp_syncing": False,
    "hardware_online": False,
    "patient": None,
}


def row_to_patient_dict(row):
    if not row:
        return None
    return {
        "id": row["id"],
        "username": row.get("username"),
        "first_name": row.get("first_name"),
        "last_name": row.get("last_name"),
        "mrn": row["mrn"],
        "name": row["name"],
        "dob": row.get("dob"),
        "age": row.get("age"),
        "sex": row.get("sex"),
        "civil_status": row.get("civil_status"),
        "phone": row.get("phone"),
        "occupation": row.get("occupation"),
        "philhealth_id": row.get("philhealth_id"),
        "allergies": row.get("allergies"),
        "spouse": row.get("spouse_json"),
        "children": row.get("children_json") or [],
    }


# ================= SENSOR DRIVERS =================
def read_mlx_raw_c(bus, register):
    raw = bus.read_word_data(MLX90614_ADDR, register)
    if raw & 0x8000:
        raise ValueError("MLX90614 error flag")
    return (raw * 0.02) - 273.15


def get_accurate_temp(bus, samples=10, delay=0.025):
    ambient_readings = []
    object_readings = []
    for _ in range(samples):
        try:
            amb = read_mlx_raw_c(bus, REG_AMBIENT_TEMP)
            obj = read_mlx_raw_c(bus, REG_OBJECT_TEMP)
            if -20 < amb < 60 and 15 < obj < 45:
                ambient_readings.append(amb)
                object_readings.append(obj)
        except (OSError, ValueError):
            pass
        time.sleep(delay)

    if len(object_readings) < 4:
        return None, None

    object_readings.sort()
    trim = max(1, len(object_readings) // 5)
    filtered_obj = statistics.mean(object_readings[trim:-trim])
    filtered_amb = statistics.median(ambient_readings)
    return round(filtered_amb, 2), round(filtered_obj, 2)


def setup_max30102(bus):
    part_id = bus.read_byte_data(MAX30102_ADDR, REG_PART_ID)
    if part_id != 0x15:
        raise RuntimeError(f"Unexpected MAX30102 Part ID: {hex(part_id)}")

    bus.write_byte_data(MAX30102_ADDR, REG_MODE_CONFIG, 0x40)
    time.sleep(0.2)
    bus.read_byte_data(MAX30102_ADDR, 0x00)
    bus.read_byte_data(MAX30102_ADDR, 0x01)
    bus.write_byte_data(MAX30102_ADDR, REG_FIFO_WR_PTR, 0x00)
    bus.write_byte_data(MAX30102_ADDR, REG_OVF_COUNTER, 0x00)
    bus.write_byte_data(MAX30102_ADDR, REG_FIFO_RD_PTR, 0x00)

    bus.write_byte_data(MAX30102_ADDR, REG_FIFO_CONFIG, 0x5F)
    bus.write_byte_data(MAX30102_ADDR, REG_MODE_CONFIG, 0x03)
    bus.write_byte_data(MAX30102_ADDR, REG_SPO2_CONFIG, 0x27)
    bus.write_byte_data(MAX30102_ADDR, REG_LED1_PA, 0x3C)
    bus.write_byte_data(MAX30102_ADDR, REG_LED2_PA, 0x3C)


def read_max30102_window(bus, duration_sec=3.0):
    red_samples = []
    ir_samples = []

    bus.write_byte_data(MAX30102_ADDR, REG_FIFO_WR_PTR, 0x00)
    bus.write_byte_data(MAX30102_ADDR, REG_OVF_COUNTER, 0x00)
    bus.write_byte_data(MAX30102_ADDR, REG_FIFO_RD_PTR, 0x00)
    time.sleep(0.05)

    end_time = time.time() + duration_sec
    while time.time() < end_time:
        wr_ptr = bus.read_byte_data(MAX30102_ADDR, REG_FIFO_WR_PTR) & 0x1F
        rd_ptr = bus.read_byte_data(MAX30102_ADDR, REG_FIFO_RD_PTR) & 0x1F
        ovf = bus.read_byte_data(MAX30102_ADDR, REG_OVF_COUNTER) & 0x1F

        if ovf > 0:
            num_samples = 32
        elif wr_ptr >= rd_ptr:
            num_samples = wr_ptr - rd_ptr
        else:
            num_samples = (32 - rd_ptr) + wr_ptr

        for _ in range(num_samples):
            data = bus.read_i2c_block_data(MAX30102_ADDR, REG_FIFO_DATA, 6)
            red = ((data[0] & 0x03) << 16) | (data[1] << 8) | data[2]
            ir = ((data[3] & 0x03) << 16) | (data[4] << 8) | data[5]
            red_samples.append(red)
            ir_samples.append(ir)

        time.sleep(0.04)

    return red_samples, ir_samples


def calculate_bpm_spo2(red_samples, ir_samples):
    if len(ir_samples) < 20:
        return None, None, f"Buffering ({len(ir_samples)} samples)"

    ir_dc = statistics.mean(ir_samples)
    red_dc = statistics.mean(red_samples)

    if ir_dc < FINGER_THRESHOLD:
        return None, None, "Place finger on MAX30102"

    ac_ir = []
    win = 4
    for i in range(win, len(ir_samples) - win):
        local_avg = sum(ir_samples[i - win : i + win + 1]) / (2 * win + 1)
        ac_ir.append(ir_samples[i] - local_avg)

    threshold = max(ac_ir) * 0.45
    peaks = []
    min_peak_dist = 8

    for i in range(1, len(ac_ir) - 1):
        if ac_ir[i] > threshold and ac_ir[i] > ac_ir[i - 1] and ac_ir[i] >= ac_ir[i + 1]:
            if not peaks or (i - peaks[-1]) >= min_peak_dist:
                peaks.append(i)

    if len(peaks) < 2:
        return None, None, "Hold finger still..."

    intervals_sec = [(peaks[i] - peaks[i - 1]) / 25.0 for i in range(1, len(peaks))]
    bpm = round(60.0 / statistics.median(intervals_sec), 1)

    if not (40 <= bpm <= 180):
        return None, None, "Unstable pulse"

    red_ac = (max(red_samples) - min(red_samples)) / 2.0
    ir_ac = (max(ir_samples) - min(ir_samples)) / 2.0
    if ir_ac == 0 or red_dc == 0:
        return bpm, None, "Weak signal"

    r_ratio = (red_ac / red_dc) / (ir_ac / ir_dc)
    spo2 = round(max(70.0, min(100.0, 110.0 - 25.0 * r_ratio)), 1)
    return bpm, spo2, "OK"


# ================= BACKGROUND I2C SENSOR LOOP =================
def sensor_worker():
    while True:
        try:
            with SMBus(MLX_I2C_BUS) as bus_mlx, SMBus(MAX_I2C_BUS) as bus_max:
                setup_max30102(bus_max)
                try:
                    while True:
                        red_buf, ir_buf = read_max30102_window(bus_max, duration_sec=3.0)
                        bpm, spo2, pulse_status = calculate_bpm_spo2(red_buf, ir_buf)
                        amb, skin_c = get_accurate_temp(bus_mlx)

                        mlx_ok = amb is not None
                        max_ok = len(ir_buf) >= 20

                        if mlx_ok:
                            body_c = round(skin_c + SKIN_TO_CORE_OFFSET_C, 2)
                            temp_status = "Target in range" if skin_c > 31.5 else "Move closer (1-3 cm)"
                        else:
                            body_c = None
                            temp_status = "MLX90614 read error"

                        with state_lock:
                            latest_vitals.update({
                                "timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                                "ambient_c": amb,
                                "skin_c": skin_c,
                                "body_c": body_c,
                                "temp_status": temp_status,
                                "bpm": bpm,
                                "spo2": spo2,
                                "pulse_status": pulse_status,
                                "hardware_online": mlx_ok and max_ok,
                            })
                finally:
                    try:
                        bus_max.write_byte_data(MAX30102_ADDR, REG_MODE_CONFIG, 0x80)
                    except OSError:
                        pass
        except Exception as exc:
            with state_lock:
                latest_vitals["hardware_online"] = False
                latest_vitals["pulse_status"] = f"Hardware error: {exc}"
            time.sleep(2.0)


# ================= BACKGROUND OMRON BLE SYNC WORKER =================
def omron_sync_worker():
    global bp_sync_in_progress
    with state_lock:
        latest_vitals["bp_syncing"] = True
        latest_vitals["bp_status"] = "Scanning BLE for OMRON (make sure BT icon is blinking)..."

    try:
        if not HARDWARE_AVAILABLE:
            time.sleep(1.5)
            sys_val = random.randint(114, 126)
            dia_val = random.randint(74, 84)
            bpm_val = random.randint(68, 82)
            mov_val = 0

            with state_lock:
                latest_vitals.update({
                    "omron_sys": sys_val,
                    "omron_dia": dia_val,
                    "omron_bpm": bpm_val,
                    "omron_mov": mov_val,
                    "bp_status": f"[Simulated] Synced at {datetime.now().strftime('%H:%M:%S')} (Pulse: {bpm_val} BPM)",
                })
            return

        cmd = ["python3", "omblepy.py", "-d", OMRON_DRIVER, "-m", OMRON_MAC]
        result = subprocess.run(cmd, cwd=OMBLEPY_DIR, capture_output=True, text=True, timeout=45)

        if result.returncode != 0:
            with state_lock:
                latest_vitals["bp_status"] = "BLE connection failed — press BT button on OMRON & retry"
            return

        user1_csv = os.path.join(OMBLEPY_DIR, "user1.csv")
        if not os.path.exists(user1_csv):
            with state_lock:
                latest_vitals["bp_status"] = "Sync finished, but user1.csv not found"
            return

        with open(user1_csv, newline="") as f:
            rows = list(csv.DictReader(f))

        if not rows:
            with state_lock:
                latest_vitals["bp_status"] = "No BP measurements stored on monitor"
            return

        latest = rows[-1]
        sys_val = int(latest["sys"])
        dia_val = int(latest["dia"])
        bpm_val = int(latest["bpm"])
        mov_val = int(latest["mov"])

        status_msg = f"Synced at {datetime.now().strftime('%H:%M:%S')} (Pulse: {bpm_val} BPM)"
        if mov_val == 1:
            status_msg += " [Warning: Movement detected]"

        with state_lock:
            latest_vitals.update({
                "omron_sys": sys_val,
                "omron_dia": dia_val,
                "omron_bpm": bpm_val,
                "omron_mov": mov_val,
                "bp_status": status_msg,
            })

    except subprocess.TimeoutExpired:
        with state_lock:
            latest_vitals["bp_status"] = "BLE timed out — press BT button on OMRON & retry"
    except Exception as exc:
        with state_lock:
            latest_vitals["bp_status"] = f"BLE Error: {exc}"
    finally:
        with state_lock:
            latest_vitals["bp_syncing"] = False
        bp_sync_in_progress = False


# ================= SUPABASE AUTHENTICATION ROUTES =================
@app.route("/api/register", methods=["POST"])
def register_patient():
    data = request.get_json(silent=True) or {}
    first_name = (data.get("first_name") or "").strip()
    last_name = (data.get("last_name") or "").strip()

    if not first_name or not last_name:
        return jsonify({"ok": False, "error": "First Name and Last Name are required."}), 400

    full_name = f"{first_name} {last_name}"
    mrn = (data.get("mrn") or "").strip() or f"MRN-{datetime.now().strftime('%Y%m%d%H%M%S')}"
    username = f"{first_name.lower()}.{last_name.lower()}".replace(" ", "")

    spouse_name = (data.get("spouse_name") or "").strip()
    spouse_obj = (
        {
            "name": spouse_name,
            "age": (data.get("spouse_age") or "").strip(),
            "sex": (data.get("spouse_sex") or "").strip(),
        }
        if spouse_name
        else None
    )
    children_raw = (data.get("children") or "").strip()
    children_list = [{"name": c.strip()} for c in children_raw.split(",") if c.strip()]

    new_record = {
        "username": f"{username}_{random.randint(100, 999)}",
        "password_hash": "",
        "first_name": first_name,
        "last_name": last_name,
        "mrn": mrn,
        "name": full_name,
        "dob": (data.get("dob") or "").strip(),
        "age": (data.get("age") or "").strip(),
        "sex": (data.get("sex") or "").strip(),
        "civil_status": (data.get("civil_status") or "").strip(),
        "phone": (data.get("phone") or "").strip(),
        "occupation": (data.get("occupation") or "").strip(),
        "philhealth_id": (data.get("philhealth_id") or "").strip(),
        "allergies": (data.get("allergies") or "None").strip(),
        "spouse_json": spouse_obj,
        "children_json": children_list,
    }

    try:
        res = supabase.table("patients").insert(new_record).execute()
        row = res.data[0]
    except Exception as exc:
        err_str = str(exc).lower()
        if "duplicate" in err_str or "unique" in err_str or "23505" in err_str:
            return jsonify({"ok": False, "error": "Patient MRN already exists."}), 409
        return jsonify({"ok": False, "error": f"Supabase error: {exc}"}), 500

    patient_dict = row_to_patient_dict(row)
    session["patient_id"] = patient_dict["id"]
    with state_lock:
        latest_vitals["patient"] = patient_dict

    return jsonify({"ok": True, "patient": patient_dict})


@app.route("/api/login", methods=["POST"])
def login_patient():
    data = request.get_json(silent=True) or {}
    last_name = (data.get("last_name") or "").strip()
    first_name = (data.get("first_name") or "").strip()

    if not last_name or not first_name:
        return jsonify({"ok": False, "error": "Please enter both Last Name and First Name."}), 400

    try:
        res = (
            supabase.table("patients")
            .select("*")
            .ilike("last_name", last_name)
            .ilike("first_name", first_name)
            .limit(1)
            .execute()
        )
        row = res.data[0] if res.data else None
    except Exception as exc:
        return jsonify({"ok": False, "error": f"Database connection error: {exc}"}), 500

    if not row:
        return jsonify({
            "ok": False,
            "error": f"No record found for {last_name}, {first_name}."
        }), 404

    patient_dict = row_to_patient_dict(row)
    session["patient_id"] = patient_dict["id"]
    with state_lock:
        latest_vitals["patient"] = patient_dict

    return jsonify({"ok": True, "patient": patient_dict})


@app.route("/api/logout", methods=["POST"])
def logout_patient():
    session.pop("patient_id", None)
    with state_lock:
        latest_vitals["patient"] = None
        latest_vitals["omron_sys"] = None
        latest_vitals["omron_dia"] = None
        latest_vitals["omron_bpm"] = None
        latest_vitals["bp_status"] = "Ready (Press BT on cuff, then click Sync)"
    return jsonify({"ok": True})


@app.route("/api/me")
def current_patient():
    pid = session.get("patient_id")
    if not pid:
        return jsonify({"patient": None})
    try:
        res = supabase.table("patients").select("*").eq("id", pid).limit(1).execute()
        row = res.data[0] if res.data else None
    except Exception:
        row = None

    patient_dict = row_to_patient_dict(row)
    with state_lock:
        latest_vitals["patient"] = patient_dict
    return jsonify({"patient": patient_dict})


# ================= SCREEN NAVIGATION ROUTES =================
@app.route("/")
def intro_screen():
    if session.get("patient_id"):
        return redirect(url_for("kiosk_screen"))
    return render_template("intro.html")


@app.route("/login")
def login_screen():
    if session.get("patient_id"):
        return redirect(url_for("kiosk_screen"))
    return render_template("login.html")


@app.route("/kiosk")
def kiosk_screen():
    if not session.get("patient_id"):
        return redirect(url_for("login_screen"))
    return render_template("index.html")

# ================= QUEUEING, DOCTOR & HELP DESK ROUTES =================
@app.route("/queue-tv")
def queue_tv_screen():
    return render_template("queue_tv.html")


@app.route("/doctor")
def doctor_dashboard_screen():
    return render_template("doctor.html")


@app.route("/helpdesk")
def helpdesk_screen():
    return render_template("helpdesk.html")


@app.route("/api/doctors", methods=["POST"])
def create_doctor():
    data = request.get_json(silent=True) or {}
    name = (data.get("name") or "").strip()
    if not name:
        return jsonify({"ok": False, "error": "Doctor name is required"}), 400

    res = supabase.table("doctors").insert({
        "name": name,
        "specialty": (data.get("specialty") or "General Consultation").strip(),
        "schedule": (data.get("schedule") or "8:00 AM - 5:00 PM").strip(),
        "queue_prefix": (data.get("queue_prefix") or "A").strip().upper(),
        "is_on_duty": True,
    }).execute()
    return jsonify({"ok": True, "doctor": res.data[0]})


@app.route("/api/doctors/<doc_id>/duty", methods=["POST"])
def set_doctor_duty(doc_id):
    data = request.get_json(silent=True) or {}
    is_on_duty = bool(data.get("is_on_duty", True))
    supabase.table("doctors").update({"is_on_duty": is_on_duty}).eq("id", doc_id).execute()
    return jsonify({"ok": True})


@app.route("/api/doctors/<doc_id>", methods=["DELETE"])
def delete_doctor(doc_id):
    supabase.table("doctors").delete().eq("id", doc_id).execute()
    return jsonify({"ok": True})


@app.route("/api/queue/announcement", methods=["POST"])
def set_announcement():
    data = request.get_json(silent=True) or {}
    text = (data.get("announcement") or "").strip()
    supabase.table("system_settings").upsert({"key": "queue_announcement", "value": text}).execute()
    return jsonify({"ok": True})


@app.route("/api/queue/take", methods=["POST"])
def take_queue_number():
    data = request.get_json(silent=True) or {}
    visit_type = (data.get("visit_type") or "Checkup").strip()
    concern = (data.get("concern") or "").strip()

    with state_lock:
        snapshot = dict(latest_vitals)
        patient = snapshot.get("patient")

    if not patient or not isinstance(patient, dict):
        return jsonify({"ok": False, "error": "Please log in as a patient first."}), 401

    docs_res = supabase.table("doctors").select("*").eq("is_on_duty", True).order("created_at").execute()
    on_duty_docs = docs_res.data or []
    if not on_duty_docs:
        return jsonify({"ok": False, "error": "No doctors are currently on duty. Please notify the Help Desk."}), 400

    # Assign to the on-duty doctor with the shortest active queue
    tickets_res = supabase.table("queue_tickets").select("id, doctor_id, status").in_("status", ["waiting", "serving"]).execute()
    active_tickets = tickets_res.data or []
    assigned_doc = min(
        on_duty_docs,
        key=lambda d: sum(1 for t in active_tickets if t.get("doctor_id") == d["id"]),
    )

    today_start = datetime.now().strftime("%Y-%m-%dT00:00:00")
    count_res = (
        supabase.table("queue_tickets")
        .select("id")
        .eq("doctor_id", assigned_doc["id"])
        .gte("created_at", today_start)
        .execute()
    )
    seq = len(count_res.data or []) + 1
    prefix = assigned_doc.get("queue_prefix") or "A"
    queue_number = f"{prefix}-{seq:03d}"

    meta_parts = [
        f"{patient.get('age')} y" if patient.get("age") else None,
        patient.get("sex"),
        patient.get("civil_status"),
        "PhilHealth member" if patient.get("philhealth_id") else None,
    ]
    patient_meta = " · ".join([p for p in meta_parts if p])

    new_ticket = {
        "queue_number": queue_number,
        "visit_type": visit_type,
        "status": "waiting",
        "patient_id": patient.get("id"),
        "patient_name": patient.get("name"),
        "patient_mrn": patient.get("mrn"),
        "patient_meta": patient_meta,
        "allergies": patient.get("allergies") or "None",
        "concern": concern,
        "vitals_snapshot": {
            "body_c": snapshot.get("body_c"),
            "bpm": snapshot.get("bpm"),
            "spo2": snapshot.get("spo2"),
            "omron_sys": snapshot.get("omron_sys"),
            "omron_dia": snapshot.get("omron_dia"),
        },
        "doctor_id": assigned_doc["id"],
        "doctor_name": assigned_doc["name"],
    }

    ins = supabase.table("queue_tickets").insert(new_ticket).execute()
    return jsonify({"ok": True, "ticket": ins.data[0]})


@app.route("/api/queue/state")
def queue_public_state():
    docs_res = supabase.table("doctors").select("*").order("created_at").execute()
    all_docs = docs_res.data or []
    on_duty_docs = [d for d in all_docs if d.get("is_on_duty")]

    today_start = datetime.now().strftime("%Y-%m-%dT00:00:00")
    t_res = supabase.table("queue_tickets").select("*").gte("created_at", today_start).order("created_at").execute()
    tickets = t_res.data or []

    ann_res = supabase.table("system_settings").select("value").eq("key", "queue_announcement").limit(1).execute()
    announcement = ann_res.data[0]["value"] if ann_res.data else ""

    board = []
    for d in on_duty_docs:
        doc_tickets = [t for t in tickets if t.get("doctor_id") == d["id"]]
        serving = [t for t in doc_tickets if t["status"] == "serving"]
        waiting = [t for t in doc_tickets if t["status"] == "waiting"]
        done = [t for t in doc_tickets if t["status"] in ("completed", "no_show")]

        current = serving[-1] if serving else None
        prev_t = done[-1] if done else None
        next_t = waiting[0] if waiting else None

        board.append({
            "id": d["id"],
            "name": d["name"],
            "specialty": d.get("specialty"),
            "now_serving": current["queue_number"] if current else "0",
            "called_at": current.get("called_at") if current else None,
            "prev_num": prev_t["queue_number"] if prev_t else "---",
            "next_num": next_t["queue_number"] if next_t else "---",
        })

    return jsonify({
        "announcement": announcement,
        "doctors": board,
        "all_doctors": all_docs,
    })


@app.route("/api/doctor/board")
def doctor_board():
    doctor_id = request.args.get("doctor_id") or ""
    docs_res = supabase.table("doctors").select("*").order("created_at").execute()
    all_docs = docs_res.data or []

    if not doctor_id and all_docs:
        doctor_id = all_docs[0]["id"]

    today_start = datetime.now().strftime("%Y-%m-%dT00:00:00")
    t_res = (
        supabase.table("queue_tickets")
        .select("*")
        .eq("doctor_id", doctor_id)
        .gte("created_at", today_start)
        .order("created_at")
        .execute()
    )
    tickets = t_res.data or []

    serving = next((t for t in tickets if t["status"] == "serving"), None)
    waiting = [t for t in tickets if t["status"] == "waiting"]
    seen = [t for t in tickets if t["status"] in ("completed", "no_show")]

    return jsonify({
        "doctors": all_docs,
        "serving": serving,
        "waiting": waiting,
        "seen": seen,
    })


@app.route("/api/queue/call-next", methods=["POST"])
def call_next_in_queue():
    data = request.get_json(silent=True) or {}
    doctor_id = data.get("doctor_id")
    if not doctor_id:
        return jsonify({"ok": False}), 400

    now_iso = datetime.now().isoformat()
    # Complete any currently serving ticket for this doctor
    supabase.table("queue_tickets").update({
        "status": "completed",
        "completed_at": now_iso,
    }).eq("doctor_id", doctor_id).eq("status", "serving").execute()

    today_start = datetime.now().strftime("%Y-%m-%dT00:00:00")
    next_res = (
        supabase.table("queue_tickets")
        .select("*")
        .eq("doctor_id", doctor_id)
        .eq("status", "waiting")
        .gte("created_at", today_start)
        .order("created_at")
        .limit(1)
        .execute()
    )
    if not next_res.data:
        return jsonify({"ok": True, "ticket": None})

    next_ticket = next_res.data[0]
    upd = (
        supabase.table("queue_tickets")
        .update({"status": "serving", "called_at": now_iso})
        .eq("id", next_ticket["id"])
        .execute()
    )
    return jsonify({"ok": True, "ticket": upd.data[0]})


@app.route("/api/queue/<ticket_id>/call-again", methods=["POST"])
def call_ticket_again(ticket_id):
    supabase.table("queue_tickets").update({
        "called_at": datetime.now().isoformat()
    }).eq("id", ticket_id).execute()
    return jsonify({"ok": True})


@app.route("/api/queue/<ticket_id>/update", methods=["POST"])
def update_queue_ticket(ticket_id):
    data = request.get_json(silent=True) or {}
    allowed = {"status", "soap_s", "soap_o", "soap_a", "soap_p", "medications_json"}
    updates = {k: v for k, v in data.items() if k in allowed}
    if updates.get("status") in ("completed", "no_show"):
        updates["completed_at"] = datetime.now().isoformat()

    res = supabase.table("queue_tickets").update(updates).eq("id", ticket_id).execute()
    return jsonify({"ok": True, "ticket": res.data[0] if res.data else None})

# ================= TELEMETRY & DATA ROUTES =================
@app.route("/stream")
def stream():
    @stream_with_context
    def event_stream():
        last_sent = None
        while True:
            with state_lock:
                payload = json.dumps(latest_vitals)
            if payload != last_sent:
                yield f"data: {payload}\n\n"
                last_sent = payload
            time.sleep(0.5)

    return Response(
        event_stream(),
        mimetype="text/event-stream",
        headers={"Cache-Control": "no-cache", "X-Accel-Buffering": "no"},
    )


@app.route("/api/patient", methods=["POST", "DELETE"])
def manage_patient():
    with state_lock:
        if request.method == "DELETE":
            latest_vitals["patient"] = None
            return jsonify({"status": "cleared"})
        data = request.get_json(silent=True) or {}
        latest_vitals["patient"] = data if data else None
        return jsonify({"status": "updated", "patient": latest_vitals["patient"]})


@app.route("/api/sync-bp", methods=["POST"])
def trigger_bp_sync():
    global bp_sync_in_progress
    if bp_sync_in_progress:
        return jsonify({"started": False, "message": "OMRON sync already running..."})

    bp_sync_in_progress = True
    threading.Thread(target=omron_sync_worker, daemon=True).start()
    return jsonify({"started": True, "message": "Started OMRON BLE sync"})


@app.route("/api/save", methods=["POST"])
def save_snapshot():
    with state_lock:
        snapshot = dict(latest_vitals)

    patient_info = snapshot.get("patient")
    if isinstance(patient_info, dict):
        patient_db_id = patient_info.get("id")
        snapshot["patient_mrn"] = patient_info.get("mrn", "")
        snapshot["patient_name"] = patient_info.get("name", "")
        snapshot["philhealth_id"] = patient_info.get("philhealth_id", "")
    else:
        patient_db_id = None
        snapshot["patient_mrn"] = "GUEST"
        snapshot["patient_name"] = str(patient_info) if patient_info else "Walk-in Guest"
        snapshot["philhealth_id"] = ""

    # 1. Push vital record to Supabase cloud PostgreSQL
    cloud_saved = False
    try:
        supabase.table("vital_records").insert({
            "patient_id": patient_db_id,
            "patient_mrn": snapshot["patient_mrn"],
            "patient_name": snapshot["patient_name"],
            "philhealth_id": snapshot["philhealth_id"],
            "ambient_c": snapshot["ambient_c"],
            "skin_c": snapshot["skin_c"],
            "body_c": snapshot["body_c"],
            "bpm": snapshot["bpm"],
            "spo2": snapshot["spo2"],
            "omron_sys": snapshot["omron_sys"],
            "omron_dia": snapshot["omron_dia"],
            "omron_bpm": snapshot["omron_bpm"],
            "omron_mov": snapshot["omron_mov"],
        }).execute()
        cloud_saved = True
    except Exception as exc:
        print(f"[Supabase Warning] Could not upload vital record: {exc}")

    # 2. Always append to local CSV backup
    os.makedirs(os.path.dirname(os.path.abspath(CSV_LOG_PATH)), exist_ok=True)
    file_exists = os.path.isfile(CSV_LOG_PATH)
    fieldnames = [
        "timestamp",
        "patient_mrn",
        "patient_name",
        "philhealth_id",
        "ambient_c",
        "skin_c",
        "body_c",
        "bpm",
        "spo2",
        "omron_sys",
        "omron_dia",
        "omron_bpm",
        "omron_mov",
    ]
    with open(CSV_LOG_PATH, "a", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames, extrasaction="ignore")
        if not file_exists:
            writer.writeheader()
        writer.writerow(snapshot)

    return jsonify({"saved": True, "cloud_saved": cloud_saved, "record": snapshot})


def _get_code_mtime():
    files = [
        os.path.join(BASE_DIR, "app.py"),
        os.path.join(BASE_DIR, "templates", "intro.html"),
        os.path.join(BASE_DIR, "templates", "login.html"),
        os.path.join(BASE_DIR, "templates", "index.html"),
    ]
    return max((os.path.getmtime(f) for f in files if os.path.exists(f)), default=0)


@app.route("/api/dev-version")
def dev_version():
    return jsonify({"mtime": _get_code_mtime()})


if __name__ == "__main__":
    # Spawn sensor_worker ONLY inside the active Werkzeug child process when use_reloader=True
    if os.environ.get("WERKZEUG_RUN_MAIN") == "true":
        worker = threading.Thread(target=sensor_worker, daemon=True)
        worker.start()

    app.run(host="0.0.0.0", port=5000, debug=True, use_reloader=True, threaded=True)