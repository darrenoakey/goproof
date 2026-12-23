"""Which files of each lane the integrated branch lacks, and which differ.

  python3 -I integrated.py NATIVE [BRANCH]

Reads git only: the committed head of every lane/* branch and of BRANCH
(native-parity-next). A lane's files are the .go files under the names that CONTRACT.md
gives it, wherever they are, and everything in docs/parity-lanes/LANE. What is not .go
and not .md there is a fixture. Prints a report; writes nothing.

Exit status: 1 if a .go file or a fixture of a lane is missing in BRANCH, 2 if a branch or
a lane is not understood, else 0. A file that differs, or a missing .md, is listed only:
a lane may be ahead of what its review has cleared. A missing file is marked LEFT OUT if
the lane had it before a .go file of its own that BRANCH already has in the lane's present
version, and "newer" if it came after all of those. That goes by the order of the lane's commits.
"""
import pathlib, re, subprocess, sys

F, V = "internal/nativegobra/front/", "internal/nativegobra/"
OWN = {  # after CONTRACT.md; the first lane whose pattern fits a path has it
    "review-typing": [V + r"(front/)?raw_review_typing_\w+\.go", r"docs/parity-lanes/review/TYPING\.md"],
    "review-2": [V + r"(front/)?raw_review2_\w+\.go", r"docs/parity-lanes/review/PROOFS2\.md"],
    "review": [V + r"(front/)?raw_review_\w+\.go", r"cmd/goproof-parity/.+", r"docs/parity-lanes/review/.+"],
    "frontend": [V + r"(front/)?raw_fe_\w+\.go", F + r"(raw|raw_const|raw_pure|raw_opaque|raw_ghost|expr|contract)\.go"],
    "types": [V + r"(front/)?raw_ty_\w+\.go"],
    "flow": [V + r"(front/)?raw_flow_\w+\.go", F + r"raw_package\w*\.go"],
    "heap": [V + r"(front/)?raw_heap_\w+\.go", F + r"raw_(perm|fieldperm|array\w*|slice\w*|record\w*)\.go", V + r"slices\.go"],
    "abstraction": [V + r"(front/)?raw_abs_\w+\.go"],
    "collections": [V + r"(front/)?raw_coll_\w+\.go"],
    "solver": [V + r"(front/)?raw_th_\w+\.go", r"solver/.+", V + r"(linear|affine|replay)\.go"],
    "inventory": [],
}


def main(native, branch="native-parity-next"):
    trees = sorted(p for p in pathlib.Path(native).resolve().glob("*") if (p / ".git").exists())
    if not trees: raise SystemExit(f"no worktree below {native}")
    def git(*a):
        r = subprocess.run(["git", "-C", str(trees[0]), *a], capture_output=True, text=True)
        if r.returncode: print(f"git {' '.join(a)}: {r.stderr.strip()}", file=sys.stderr); raise SystemExit(2)
        return r.stdout
    def tree(ref):
        """path -> blob"""
        rows = (x.split("\t", 1) for x in git("ls-tree", "-r", "-z", ref).split("\0") if x)
        return {path: meta.split()[2] for meta, path in rows}
    def last(ref, path): return git("log", "-1", "--format=%h", ref, "--", path).strip() or "-"
    def owner(path):
        for lane, patterns in OWN.items():
            if any(re.fullmatch(p, path) for p in patterns): return lane
        m = re.match(r"docs/parity-lanes/([\w-]+)/", path)
        return m[1] if m and m[1] in OWN else None
    def kind(path): return "go" if path.endswith(".go") else "document" if path.endswith(".md") else "fixture"

    refs = dict(x.split() for x in git("for-each-ref", "--format=%(refname:lstrip=3) %(objectname)", "refs/heads/lane").splitlines())
    head = git("rev-parse", "--verify", branch + "^{commit}").strip()
    there, lacking, left, summary, detail = tree(head), 0, 0, [], []
    def commits(ref):
        """path -> (place of its first commit, place of its last commit), 0 the oldest"""
        out = {}
        for at, block in enumerate(git("log", "--reverse", "--topo-order", "-m", "--first-parent", "--name-only", "--format=%x01%h", ref).split("\1")[1:]):
            for path in block.splitlines()[1:]:
                if path: out[path] = (out.get(path, (at,))[0], at)
        return out
    for lane in OWN:
        if lane not in refs: print(f"no branch lane/{lane}", file=sys.stderr); raise SystemExit(2)
        here = {p: b for p, b in tree(refs[lane]).items() if owner(p) == lane}
        missing = sorted(p for p in here if p not in there)
        differ = sorted(p for p in here if p in there and there[p] != here[p])
        extra = sorted(p for p in there if owner(p) == lane and p not in here)
        when = commits(refs[lane]) if missing else {}
        level = max((when[p][1] for p in here if there.get(p) == here[p] and kind(p) == "go" and p in when), default=-1)
        out = {p for p in missing if p in when and when[p][0] <= level}; left += sum(kind(p) != "document" for p in out)
        hard = [p for p in missing if kind(p) != "document"]
        lacking += len(hard)
        n = lambda ps, k: sum(kind(p) == k for p in ps)
        summary.append([lane, refs[lane][:7], len(here)] + [n(missing, k) for k in ("go", "fixture", "document")] + [len(out)] + [n(differ, k) for k in ("go", "fixture", "document")] + [len(extra)])
        if not missing + differ + extra: continue
        detail += ["", f"## {lane}, lane/{lane} {refs[lane][:7]}", ""]
        detail += [f"MISSING, {'LEFT OUT' if p in out else 'newer'}  {p}  ({kind(p)}; lane {last(refs[lane], p)})" for p in missing]
        for p in differ:
            old = git("log", "-1", "--format=%h", f"--find-object={there[p]}", refs[lane], "--", p).strip()
            detail.append(f"differs  {p}  ({kind(p)}; lane {last(refs[lane], p)}, {branch} {last(head, p)}, {'an older version of the lane' if old else 'a version the lane never had'})")
        detail += [f"only in {branch}  {p}  ({kind(p)}; {last(head, p)})" for p in extra]
    print(f"# Lanes against {branch} {head[:7]}\n\nCommitted files only. MISSING counts for the exit status, except documents.\n")
    print("| lane | head | files | missing .go | missing fixtures | missing .md | of these left out | differing .go | differing fixtures | differing .md | only in " + branch + " |\n|" + "---|" * 11)
    for row in summary: print("| " + " | ".join(map(str, row)) + " |")
    other = sorted(set(refs) - set(OWN))
    if other: print("\nBranches that are no lane of CONTRACT.md, not compared: " + ", ".join(f"lane/{x} {refs[x][:7]}" for x in other))
    print("\n".join(detail))
    print(f"\n{lacking} .go files or fixtures are missing, {left} of them left out")
    return 1 if lacking else 0


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3): print(__doc__, file=sys.stderr); raise SystemExit(2)
    raise SystemExit(main(*sys.argv[1:]))
