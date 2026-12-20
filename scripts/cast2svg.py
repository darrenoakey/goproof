#!/usr/bin/env python3
"""Render the final screen of an asciicast v2 recording as a static SVG.

usage: cast2svg.py IN.cast OUT.svg

The SVG shows exactly the text the recorded command printed (wrapped at the
recording's terminal width), with the command and measured elapsed time from
the cast header in its caption. No text is added to or removed from the run.
"""
import html
import json
import re
import sys

ANSI = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]")


def main() -> int:
    src, dst = sys.argv[1], sys.argv[2]
    lines = open(src, encoding="utf-8").read().splitlines()
    header = json.loads(lines[0])
    text = "".join(json.loads(l)[2] for l in lines[1:])
    text = ANSI.sub("", text).replace("\r\n", "\n").replace("\r", "\n")
    width = header["width"]
    rows = []
    for line in text.rstrip("\n").split("\n"):
        line = line.rstrip()
        while len(line) > width:
            rows.append(line[:width])
            line = line[width:]
        rows.append(line)

    cw, lh, pad, bar = 8.4, 19, 18, 34
    w = int(width * cw + 2 * pad)
    h = int(bar + pad + len(rows) * lh + pad + 26)
    caption = (f'{header["command"]}  ·  recorded run, {header["elapsed_seconds"]:.1f} s '
               f'wall, exit {header["exit_code"]}')

    def color(row: str) -> str:
        if row.startswith("$ "):
            return "#7ee787"
        if "not-proved" in row or "might" in row:
            return "#ff9b8f"
        if row.lstrip().startswith("proved") or "verdict=proved" in row or row.startswith("as expected"):
            return "#7dd3fc"
        return "#d1d9e0"

    out = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" '
           f'role="img" aria-labelledby="t d">',
           f'<title id="t">{html.escape(header["title"])}</title>',
           f'<desc id="d">{html.escape(text.strip())}</desc>',
           f'<rect width="{w}" height="{h}" rx="10" fill="#0d1117"/>',
           f'<rect width="{w}" height="{bar}" rx="10" fill="#161b22"/>',
           f'<rect y="{bar - 10}" width="{w}" height="10" fill="#161b22"/>',
           '<circle cx="20" cy="17" r="6" fill="#ff5f57"/><circle cx="40" cy="17" r="6" fill="#febc2e"/>'
           '<circle cx="60" cy="17" r="6" fill="#28c840"/>',
           f'<g font-family="ui-monospace, SFMono-Regular, Menlo, Consolas, monospace" font-size="14" '
           f'xml:space="preserve">']
    y = bar + pad + 12
    for row in rows:
        out.append(f'<text x="{pad}" y="{y}" fill="{color(row)}">{html.escape(row)}</text>')
        y += lh
    out.append(f'<text x="{pad}" y="{h - 14}" fill="#8b949e" font-size="12">{html.escape(caption)}</text>')
    out.append("</g></svg>")
    open(dst, "w", encoding="utf-8").write("\n".join(out) + "\n")
    print(f"{dst}: {len(rows)} rows, {w}x{h}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
