#!/usr/bin/env python3
"""Pin upstream files that have to be proved, or that fail where Gobra fails.

usage: python3 -I pin_verdicts.py REGRESSIONS_DIR LIST

LIST has one path per line. The expected errors, lines and ids, come from the
annotations of the file alone. A file with another kind of annotation is not taken.
"""
import hashlib, json, os, re, sys

root, names = sys.argv[1:3]
here = os.path.dirname(os.path.abspath(__file__))
rows = []
for path in open(names, encoding="utf-8").read().split():
    data = open(os.path.join(root, path), "rb").read()
    lines = data.decode("utf-8").split("\n")
    errors, pending = [], []
    for i, line in enumerate(lines, 1):
        text = line.strip()
        if text.startswith("//::"):
            m = re.fullmatch(r"//:: ExpectedOutput\(([\w:]+)\)", text)
            if not m or m[1] in ("type_error", "parser_error"):
                sys.exit(f"{path}:{i}: another annotation: {text}")
            pending.append(m[1])
        elif text and not text.startswith("//"):
            errors += [{"line": i, "id": p} for p in pending]
            pending = []
    if pending or re.search(r"(?m)^\s*//\s*##\(", "\n".join(lines)):
        sys.exit(f"{path}: an annotation without code, or options")
    target = os.path.join(here, "upstream", path)
    os.makedirs(os.path.dirname(target), exist_ok=True)
    with open(target, "wb") as f:
        f.write(data)
    rows.append({"file": path, "sha256": hashlib.sha256(data).hexdigest(), "errors": errors})
with open(os.path.join(here, "manifest_verdicts.json"), "w", encoding="utf-8") as f:
    json.dump({"gobra_commit": "d2c5af5450540c502855e53f4a5af1ba7630c41f", "rows": rows}, f, indent=1)
    f.write("\n")
print(len(rows), "files,", sum(bool(r["errors"]) for r in rows), "with errors")
