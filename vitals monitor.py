import csv
import math
import os
import random
import statistics
import subprocess
import time
from datetime import datetime

import math
import random

try:
    from smbus2 import SMBus
    HARDWARE_AVAILABLE = True
except ImportError:
    HARDWARE_AVAILABLE = False
    print("[SIMULATION MODE] Running app.py on Windows without Linux I2C hardware.")

    class SMBus:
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
                temp_c = random.uniform(25.5, 27.5) if register == 0x06 else random.uniform(33.9, 34.6)
                return int((temp_c + 273.15) / 0.02)
            return 0

        def read_byte_data(self, i2c_addr, register):
            if i2c_addr == 0x57:
                if register == 0xFF:
                    return 0x15
                if register == 0x04:
                    self.wr_ptr = (self.wr_ptr + 2) % 32
                    return self.wr_ptr
                if register == 0x06:
                    return self.rd_ptr
            return 0

        def write_byte_data(self, i2c_addr, register, value):
            if i2c_addr == 0x57 and register in (0x04, 0x06):
                self.wr_ptr = value
                self.rd_ptr = value

        def read_i2c_block_data(self, i2c_addr, register, length):
            if i2c_addr == 0x57 and register == 0x07:
                self.rd_ptr = (self.rd_ptr + 1) % 32
                self.sample_idx += 1
                phase = (2 * math.pi * self.sample_idx) / 20.0
                pulse = math.sin(phase)
                ir_val = int(85000 + 2500 * pulse)
                red_val = int(80000 + 1300 * pulse)
                return [
                    (red_val >> 16) & 0x03, (red_val >> 8) & 0xFF, red_val & 0xFF,
                    (ir_val >> 16) & 0x03, (ir_val >> 8) & 0xFF, ir_val & 0xFF,
                ]
            return [0] * length


# --- Hardware & File Configuration ---
MLX_I2C_BUS = 3
MAX_I2C_BUS = 1

OMBLEPY_DIR = "/home/pace/omblepy"
OMRON_MAC = "D1:46:01:46:58:A0"
OMRON_DRIVER = "HEM-7380T"  # Compatible fe4a protocol driver for HEM-7194T1-FLC

# Use local Windows project folder for CSV logging when testing off-Pi
if HARDWARE_AVAILABLE:
    LOG_FILE = "/home/pace/health_vitals_log.csv"
else:
    LOG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "health_vitals_log.csv")


# --- MLX90614 Config (Bus 3, 0x5A) ---
MLX90614_ADDR = 0x5A
REG_AMBIENT_TEMP = 0x06
REG_OBJECT_TEMP = 0x07
SKIN_TO_CORE_OFFSET_C = 2.4


# --- MAX30102 Config (Bus 1, 0x57) ---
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


# ================= MLX90614 FUNCTIONS =================
def read_mlx_raw_c(bus, register):
    raw = bus.read_word_data(MLX90614_ADDR, register)
    if raw & 0x8000:
        raise ValueError("MLX90614 sensor error flag set")
    return (raw * 0.02) - 273.15


def get_accurate_temp(bus, samples=12, delay=0.03):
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


# ================= MAX30102 FUNCTIONS =================
def setup_max30102(bus):
    part_id = bus.read_byte_data(MAX30102_ADDR, REG_PART_ID)
    if part_id != 0x15:
        raise RuntimeError(f"Unexpected MAX30102 Part ID: {hex(part_id)} (expected 0x15)")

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


def read_max30102_window(bus, duration_sec=4.0):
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
        return None, None, f"Low samples ({len(ir_samples)})"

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


# ================= OMRON HEM-7194T1-FLC BLE FUNCTIONS =================
def fetch_omron_bp(max_retries=2):
    """Connects to OMRON HEM-7194T1-FLC via omblepy and returns the latest BP record."""
    if not HARDWARE_AVAILABLE:
        print(f"[SIMULATION] Simulating OMRON BLE sync with {OMRON_MAC}...")
        time.sleep(1.0)
        return {
            "sys": random.randint(114, 126),
            "dia": random.randint(74, 84),
            "omron_bpm": random.randint(68, 82),
            "mov": 0,
            "ihb": 0,
        }

    cmd = ["python3", "omblepy.py", "-d", OMRON_DRIVER, "-m", OMRON_MAC]

    for attempt in range(1, max_retries + 1):
        print(f"[OMRON BLE] Connecting to {OMRON_MAC} (Attempt {attempt}/{max_retries})...")
        result = subprocess.run(cmd, cwd=OMBLEPY_DIR, capture_output=True, text=True)
        if result.returncode == 0:
            break
        if attempt == max_retries:
            print("[OMRON BLE] Connection failed. Make sure the Bluetooth icon is blinking on the monitor.")
            return None

    user1_csv = os.path.join(OMBLEPY_DIR, "user1.csv")
    if not os.path.exists(user1_csv):
        return None

    with open(user1_csv, newline="") as f:
        rows = list(csv.DictReader(f))

    if not rows:
        return None

    latest = rows[-1]
    return {
        "sys": int(latest["sys"]),
        "dia": int(latest["dia"]),
        "omron_bpm": int(latest["bpm"]),
        "mov": int(latest["mov"]),
        "ihb": int(latest["ihb"]),
    }


# ================= CSV LOGGING =================
def log_vitals(row_dict):
    file_exists = os.path.isfile(LOG_FILE)
    fieldnames = [
        "pi_timestamp",
        "ambient_c",
        "skin_c",
        "est_body_c",
        "max30102_bpm",
        "spo2_pct",
        "omron_sys",
        "omron_dia",
        "omron_bpm",
        "omron_mov_flag",
        "omron_ihb_flag",
    ]
    with open(LOG_FILE, "a", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=fieldnames)
        if not file_exists:
            writer.writeheader()
        writer.writerow(row_dict)


# ================= MAIN INTERACTIVE WORKFLOW =================
def main():
    print("=== Unified Vital Signs Monitor (MLX90614 + MAX30102 + OMRON HEM-7194T1-FLC) ===")
    with SMBus(MLX_I2C_BUS) as bus_mlx, SMBus(MAX_I2C_BUS) as bus_max:
        setup_max30102(bus_max)
        try:
            while True:
                print("\n--- Step 1: Measuring Temperature (MLX90614) & Pulse/SpO2 (MAX30102) ---")
                print("Hold forehead/wrist 1-3 cm from MLX90614 and place finger gently on MAX30102...")

                red_buf, ir_buf = read_max30102_window(bus_max, duration_sec=4.0)
                bpm, spo2, pulse_status = calculate_bpm_spo2(red_buf, ir_buf)
                amb, skin_c = get_accurate_temp(bus_mlx)
                est_body_c = round(skin_c + SKIN_TO_CORE_OFFSET_C, 2) if skin_c is not None else None

                print(f"Temp  -> Ambient: {amb} °C | Skin: {skin_c} °C | Est. Body: {est_body_c} °C")
                print(f"Pulse -> HR: {bpm} BPM | SpO2: {spo2}% [{pulse_status}]")

                choice = input("\nPress [Enter] to sample Temp/SpO2 again, [b] to sync OMRON BP & save all, or [q] to quit: ").strip().lower()

                if choice == "q":
                    break
                elif choice == "b":
                    print("\n--- Step 2: Syncing OMRON HEM-7194T1-FLC ---")
                    print("Press the Bluetooth button on the OMRON monitor so the BT icon blinks, then wait...")
                    bp_data = fetch_omron_bp()

                    record = {
                        "pi_timestamp": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                        "ambient_c": amb,
                        "skin_c": skin_c,
                        "est_body_c": est_body_c,
                        "max30102_bpm": bpm,
                        "spo2_pct": spo2,
                        "omron_sys": bp_data["sys"] if bp_data else "",
                        "omron_dia": bp_data["dia"] if bp_data else "",
                        "omron_bpm": bp_data["omron_bpm"] if bp_data else "",
                        "omron_mov_flag": bp_data["mov"] if bp_data else "",
                        "omron_ihb_flag": bp_data["ihb"] if bp_data else "",
                    }
                    log_vitals(record)
                    if bp_data:
                        warn = " [WARNING: Body movement detected]" if bp_data["mov"] == 1 else ""
                        print(f"BP    -> {bp_data['sys']}/{bp_data['dia']} mmHg | Pulse: {bp_data['omron_bpm']} BPM{warn}")
                    print(f"Saved complete reading to {LOG_FILE}")

        except KeyboardInterrupt:
            pass
        finally:
            bus_max.write_byte_data(MAX30102_ADDR, REG_MODE_CONFIG, 0x80)
            print("\nMAX30102 LEDs turned off. Session ended.")


if __name__ == "__main__":
    main()