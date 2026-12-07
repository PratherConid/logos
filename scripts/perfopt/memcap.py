#!/usr/bin/env python3
"""Run a command under a memory cap.

  python3 scripts/perfopt/memcap.py CAP_GB LOG -- COMMAND [ARG ...]

COMMAND runs in a session of its own, so that every process it starts (Lake, its Lean processes)
is in that session. Twice a second the PSS of all of them is summed. PSS counts a page shared by n
processes as 1/n in each, so memory-mapped .olean files are counted once. If the sum goes over
CAP_GB, the whole session is killed and the exit status is 137. Otherwise it is COMMAND's.

LOG gets the memory in use every 30 s and when it reaches a new peak by 0.5 GB, then a last line
with the peak and the exit status.
"""
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

INTERVAL = 0.5
LOG_EVERY = 30


def session_members(sid):
    for d in os.listdir('/proc'):
        if d.isdigit():
            try:
                stat = Path(f'/proc/{d}/stat').read_text()
            except OSError:
                continue
            fields = stat.rsplit(')', 1)[1].split()
            if int(fields[3]) == sid and fields[0] != 'Z':  # a zombie holds no memory
                yield int(d)


def pss_kb(pid):
    try:
        for line in Path(f'/proc/{pid}/smaps_rollup').read_text().splitlines():
            if line.startswith('Pss:'):
                return int(line.split()[1])
    except OSError:
        pass
    return 0


def kill_session(sid):
    for sig in (signal.SIGTERM, signal.SIGKILL):
        for pid in session_members(sid):
            try:
                os.kill(pid, sig)
            except OSError:
                pass
        deadline = time.time() + 5
        while time.time() < deadline and any(True for _ in session_members(sid)):
            time.sleep(0.1)


def main():
    if len(sys.argv) < 5 or sys.argv[3] != '--':
        sys.exit(__doc__)
    cap_gb, log_path, cmd = float(sys.argv[1]), Path(sys.argv[2]), sys.argv[4:]
    log_path.parent.mkdir(parents=True, exist_ok=True)
    log = open(log_path, 'a', buffering=1)

    def note(msg):
        log.write(f'{time.strftime("%H:%M:%S")}  {msg}\n')

    note(f'start, cap {cap_gb} GB: {" ".join(cmd)}')
    child = subprocess.Popen(cmd, start_new_session=True)

    def stop(signum, _frame):
        note(f'stopped by signal {signum}')
        kill_session(child.pid)
        sys.exit(128 + signum)

    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(s, stop)

    peak, logged_peak, last_log = 0.0, 0.0, time.time()
    while child.poll() is None:
        sizes = {pid: pss_kb(pid) for pid in session_members(child.pid)}
        total = sum(sizes.values()) / 2**20
        if total > peak:
            peak = total
        if sizes and (time.time() - last_log >= LOG_EVERY or peak >= logged_peak + 0.5):
            top = max(sizes, key=sizes.get)
            try:
                name = Path(f'/proc/{top}/comm').read_text().strip()
            except OSError:
                name = '?'
            note(f'{total:.2f} GB in {len(sizes)} processes; largest {name} ({top}) '
                 f'{sizes[top] / 2**20:.2f} GB')
            logged_peak, last_log = max(logged_peak, peak), time.time()
        if total > cap_gb:
            msg = f'KILLED: {total:.2f} GB is over the cap of {cap_gb} GB'
            note(msg)
            print(f'memcap: {msg}', file=sys.stderr)
            kill_session(child.pid)
            child.wait()
            note(f'peak {peak:.2f} GB; exit 137')
            sys.exit(137)
        time.sleep(INTERVAL)
    note(f'peak {peak:.2f} GB; exit {child.returncode}')
    sys.exit(child.returncode)


if __name__ == '__main__':
    main()
