#!/usr/bin/env python3
"""Pin upstream files with quantifiers, unmodified, with what upstream annotates.

usage: python3 -I pin.py REGRESSIONS_DIR LIST

LIST has one path per line, relative to REGRESSIONS_DIR, and after a space the
group: "decided" if only this lane's lowering and the shared core are needed,
"open" if another lane is, or if the file may be refused. Expected results come
from the annotations alone.
"""
import hashlib, json, os, re, sys

root, names = sys.argv[1], sys.argv[2]
here = os.path.dirname(os.path.abspath(__file__))
rows = []
for entry in open(names, encoding="utf-8"):
    path, group = entry.split()
    data = open(os.path.join(root, path), "rb").read()
    lines = data.decode("utf-8").split("\n")
    errors, ignored = [], False
    for i, line in enumerate(lines):
        s = line.strip()
        if not s.startswith("//::"):
            continue
        if s.startswith("//:: IgnoreFile"):
            ignored = True
            continue
        m = re.fullmatch(r"//:: ExpectedOutput\(([a-z_:]+)\)", s)
        if not m:
            sys.exit(f"{path}:{i + 1}: another annotation: {s}")
        j = i + 1
        while lines[j].strip().startswith("//::"):
            j += 1
        if not lines[j].strip() or lines[j].strip().startswith("//"):
            sys.exit(f"{path}:{i + 1}: no code after the annotation")
        errors.append({"line": j + 1, "id": m.group(1)})
    target = os.path.join(here, "upstream", path)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "wb") as f:
        f.write(data)
    rows.append({"file": path, "sha256": hashlib.sha256(data).hexdigest(), "group": group, "ignored_upstream": ignored, "errors": errors})
with open(os.path.join(here, "manifest.json"), "w", encoding="utf-8") as f:
    json.dump({"gobra_commit": "d2c5af5450540c502855e53f4a5af1ba7630c41f", "rows": rows}, f, indent=1)
    f.write("\n")
print(len(rows), "files")
