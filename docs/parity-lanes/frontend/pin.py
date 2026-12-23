#!/usr/bin/env python3
"""Pin upstream files whose only annotated result is type or parser errors.

usage: python3 -I pin.py REGRESSIONS_DIR LIST [KIND MANIFEST]

KIND is type_error or parser_error, MANIFEST the file name to write.

LIST has one path per line, relative to REGRESSIONS_DIR, with the group after a
space: "decided" for a file that the shared checker is meant to decide, "open"
for one that it may refuse. The expected lines come from the annotations alone.
"""
import hashlib, json, os, re, sys

root, names = sys.argv[1], sys.argv[2]
kind, manifest = sys.argv[3:5] if len(sys.argv) > 3 else ("type_error", "manifest.json")
here = os.path.dirname(os.path.abspath(__file__))
rows = []
for entry in open(names, encoding="utf-8"):
    path, group = entry.split()
    data = open(os.path.join(root, path), "rb").read()
    lines = data.decode("utf-8").split("\n")
    expected = []
    for i, line in enumerate(lines):
        if not line.strip().startswith("//::"):
            continue
        if line.strip() != f"//:: ExpectedOutput({kind})":
            sys.exit(f"{path}:{i + 1}: another annotation: {line.strip()}")
        if not lines[i + 1].strip() or lines[i + 1].strip().startswith("//"):
            sys.exit(f"{path}:{i + 1}: no code after the annotation")
        expected.append(i + 2)
    if not expected:
        sys.exit(f"{path}: no annotation")
    target = os.path.join(here, "upstream", path)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "wb") as f:
        f.write(data)
    rows.append({"file": path, "sha256": hashlib.sha256(data).hexdigest(), "group": group, f"{kind}_lines": expected})
with open(os.path.join(here, manifest), "w", encoding="utf-8") as f:
    json.dump({"gobra_commit": "d2c5af5450540c502855e53f4a5af1ba7630c41f", "rows": rows}, f, indent=1)
    f.write("\n")
print(len(rows), "files,", sum(r["group"] == "decided" for r in rows), "decided")
