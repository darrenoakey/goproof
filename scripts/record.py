#!/usr/bin/env python3
"""Record a real command into an asciicast v2 file (no editing, no speed-up).

usage: record.py OUT.cast WIDTH HEIGHT TITLE -- CMD [ARGS...]

The command runs in a pseudo-terminal; every chunk of output is stored with
the time it arrived. The cast header records the command and the measured
elapsed seconds, so the recording is an exact replay of one run.
"""
import json
import os
import pty
import select
import subprocess
import sys
import time


def main() -> int:
    out, width, height, title = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    cmd = sys.argv[sys.argv.index("--") + 1:]
    master, slave = pty.openpty()
    env = dict(os.environ, TERM="xterm-256color", COLUMNS=str(width), LINES=str(height))
    start = time.monotonic()
    proc = subprocess.Popen(cmd, stdin=slave, stdout=slave, stderr=slave, env=env, close_fds=True)
    os.close(slave)
    events = []
    while True:
        ready, _, _ = select.select([master], [], [], 0.5)
        if ready:
            try:
                data = os.read(master, 65536)
            except OSError:
                data = b""
            if not data:
                break
            events.append([round(time.monotonic() - start, 3), "o", data.decode("utf-8", "replace")])
        elif proc.poll() is not None:
            break
    code = proc.wait()
    elapsed = round(time.monotonic() - start, 3)
    header = {"version": 2, "width": width, "height": height, "timestamp": int(time.time()),
              "title": title, "command": " ".join(cmd),
              "env": {"TERM": "xterm-256color"}, "elapsed_seconds": elapsed, "exit_code": code}
    with open(out, "w", encoding="utf-8") as f:
        f.write(json.dumps(header) + "\n")
        for e in events:
            f.write(json.dumps(e) + "\n")
    print(f"recorded {len(events)} events, {elapsed}s, exit {code} -> {out}", file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main())
