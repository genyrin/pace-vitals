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
from flask import Flask, Response, jsonify, render_template, stream_with_context

try:
    from smbus2 import SMBus
    HARDWARE_AVAILABLE = True
except ImportError:
    HARDWARE_AVAILABLE = False
    print("[SIMULATION MODE] Linux I2C ('fcntl'/'smbus2') unavailable on Windows. Simulating MLX90614, MAX30102, and OMRON BLE.")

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
    CSV_LOG_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "vitals_history.csv")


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

                        if amb is not None:
                            body_c = round(skin_c + SKIN_TO_CORE_OFFSET_C, 2)
                            temp_status = "Target in range" if skin_c > 31.5 else "Move closer (1-3 cm)"
                        else:
                            body_c = None
                            temp_status = "MLX90614 read glitch"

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
                                "hardware_online": True,
                            })
                finally:
                    bus_max.write_byte_data(MAX30102_ADDR, REG_MODE_CONFIG, 0x80)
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
            time.sleep(1.5)  # Simulate BLE handshake delay on Windows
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


# ================= FLASK ROUTES =================
@app.route("/")
def index():
    return render_template("index.html")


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

    os.makedirs(os.path.dirname(os.path.abspath(CSV_LOG_PATH)), exist_ok=True)
    file_exists = os.path.isfile(CSV_LOG_PATH)
    fieldnames = [
        "timestamp",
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

    return jsonify({"saved": True, "record": snapshot})


if __name__ == "__main__":
    worker = threading.Thread(target=sensor_worker, daemon=True)
    worker.start()
    app.run(host="0.0.0.0", port=5000, debug=False, threaded=True)