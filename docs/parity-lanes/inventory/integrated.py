"""Which files of each lane the integrated branch lacks, which differ, and names declared twice.

  python3 -I integrated.py NATIVE [BRANCH]

Reads git only: the committed head of every lane/* branch and of BRANCH
(native-parity-next). A lane's files are the .go files under the names that CONTRACT.md
gives it, wherever they are, and everything in docs/parity-lanes/LANE, and for collections in
docs/parity-fixtures/collections. What is not .go and not .md there is a fixture. Prints a report; writes nothing.

Names declared twice are those at package level, single or in const ( .. ), var ( .. ) and
type ( .. ), and methods of one type. They are looked for in BRANCH, and in BRANCH with
every lane's own .go files laid over it, as they would meet if all heads were taken.

Exit status: 1 if a .go file or a fixture of a lane is missing in BRANCH, or BRANCH declares
a name twice in one package; 2 if a branch or
a lane is not understood, else 0. A file that differs, or a missing .md, is listed only:
a lane may be ahead of what its review has cleared. The border is the last commit of the
lane that BRANCH says it took: "Take lane/LANE COMMIT" at the start of a subject on BRANCH. A
missing file that the lane has at the border is LEFT OUT, and one that came later is "newer",
as it may be waiting for its review. A lane that BRANCH never took so has no border, and its missing
files are marked "no border". "Take the typing files of .." took a part, and is no border.
"""
import collections, io, pathlib, re, subprocess, sys, tarfile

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
    "collections": [V + r"(front/)?raw_coll_\w+\.go", r"docs/parity-fixtures/collections/.+"],
    "solver": [V + r"(front/)?raw_th_\w+\.go", r"solver/.+", V + r"(linear|affine|replay)\.go"],
    "inventory": [],
}


TOKEN = re.compile(r"""(?P<space>[ \t\r]+)|(?P<nl>\n)|(?P<com>//[^\n]*|/\*.*?\*/)|(?P<lit>`[^`]*`|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])+'|\.?\d[\w.]*)|(?P<id>[^\W\d]\w*)|(?P<op>\+\+|--|.)""", re.S)
NO_END = set("break case chan const continue default defer else fallthrough for func go goto if import interface map package range return select struct switch type var".split()) - {"break", "continue", "fallthrough", "return"}


def declared(src):
    """The package clause and [(name, line)] of a Go file. A method is T.name."""
    T, line, build = [], 1, bool(re.search(r"(?m)^//go:build ", src.split("\npackage ")[0]))
    def newline():
        if T and (T[-1][0] == "lit" or T[-1][0] == "id" and T[-1][1] not in NO_END or T[-1][1] in (")", "]", "}", "++", "--")): T.append(("op", ";", line))
    for m in TOKEN.finditer(src):
        k, t = m.lastgroup, m[0]
        if k == "nl" or k == "com" and "\n" in t: newline()
        elif k not in ("space", "com"): T.append((k, t, line))
        line += t.count("\n")
    newline(); T += [("op", "", line)] * 4
    out, i, n = [], 0, len(T) - 4
    def skip(i):
        """The index after the statement or group entry that starts at T[i]."""
        d = 0
        while i < n:
            t = T[i][1] if T[i][0] == "op" else ""
            if d == 0 and t in (";", ")"): return i + (t == ";")
            d += (t in ("(", "[", "{") and t != "") - (t in (")", "]", "}") and t != ""); i += 1
        return i
    def names(i):
        while T[i][0] == "id":
            out.append((T[i][1], T[i][2]))
            if T[i + 1][1] != ",": return
            i += 2
    package = T[1][1]
    while i < n:
        word = T[i][1]
        if word == "func":
            j = i + 1; of = ""
            if T[j][1] == "(":
                ids = []
                while T[j][1] != ")":
                    if T[j][1] == "[": break  # the type parameters of a generic receiver
                    if T[j][0] == "id": ids.append(T[j][1])
                    j += 1
                while T[j][1] != ")": j += 1
                of = ids[-1] + "."; j += 1
            out.append((of + T[j][1], T[j][2]))
        elif word in ("const", "var", "type"):
            if T[i + 1][1] == "(":
                j = i + 2
                while j < n and T[j][1] != ")": names(j); j = skip(j)
            else: names(i + 1)
        i = skip(i)
        if T[i][1] == ")": i += 1
    return package, [(a, l) for a, l in out if a not in ("_", "init")], build


def twice(files):
    """{(directory, package, name): [file:line]} of what is declared more than once in path -> source."""
    at = collections.defaultdict(list)
    for path, src in files.items():
        package, found, build = declared(src)
        for name, line in found: at[path.rpartition("/")[0], package, name].append(f"{path.rpartition('/')[2]}:{line}" + (" (has a build constraint)" if build else ""))
    return {k: v for k, v in at.items() if len(v) > 1}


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

    def sources(ref):
        data = subprocess.run(["git", "-C", str(trees[0]), "archive", ref], capture_output=True, check=True).stdout
        with tarfile.open(fileobj=io.BytesIO(data)) as t: return {m.name: t.extractfile(m).read().decode() for m in t if m.isfile() and m.name.endswith(".go")}
    refs = dict(x.split() for x in git("for-each-ref", "--format=%(refname:lstrip=3) %(objectname)", "refs/heads/lane").splitlines())
    head = git("rev-parse", "--verify", branch + "^{commit}").strip()
    there, lacking, left, summary, detail = tree(head), 0, 0, [], []
    took = {}  # lane -> its last commit that BRANCH took; the newest subject comes first
    for subject in git("log", "--topo-order", "--format=%s", head).splitlines():
        m = re.match(r"Take (?:lane/)?([\w-]+) ([0-9a-f]{7,40})\b", subject)
        if m and m[1] in OWN and m[1] not in took:
            took[m[1]] = git("rev-parse", "--verify", m[2] + "^{commit}").strip()
            if subprocess.run(["git", "-C", str(trees[0]), "merge-base", "--is-ancestor", took[m[1]], refs.get(m[1], head)]).returncode:
                print(f"{branch} took {m[2]}, which is not in lane/{m[1]}", file=sys.stderr); raise SystemExit(2)
    for lane in OWN:
        if lane not in refs: print(f"no branch lane/{lane}", file=sys.stderr); raise SystemExit(2)
        here = {p: b for p, b in tree(refs[lane]).items() if owner(p) == lane}
        missing = sorted(p for p in here if p not in there)
        differ = sorted(p for p in here if p in there and there[p] != here[p])
        extra = sorted(p for p in there if owner(p) == lane and p not in here)
        border = tree(took[lane]) if lane in took else {}
        out = {p for p in missing if p in border}; left += sum(kind(p) != "document" for p in out)
        waiting = int(git("rev-list", "--count", "--no-merges", f"{took[lane]}..{refs[lane]}", "--not", head)) if lane in took else "-"
        hard = [p for p in missing if kind(p) != "document"]
        lacking += len(hard)
        n = lambda ps, k: sum(kind(p) == k for p in ps)
        summary.append([lane, refs[lane][:7], took[lane][:7] if lane in took else "none", waiting, len(here)] + [n(missing, k) for k in ("go", "fixture", "document")] + [len(out)] + [n(differ, k) for k in ("go", "fixture", "document")] + [len(extra)])
        if not missing + differ + extra: continue
        detail += ["", f"## {lane}, lane/{lane} {refs[lane][:7]}", ""]
        detail += [f"MISSING, {'LEFT OUT' if p in out else 'newer' if lane in took else 'no border'}  {p}  ({kind(p)}; lane {last(refs[lane], p)})" for p in missing]
        for p in differ:
            old = git("log", "-1", "--format=%h", f"--find-object={there[p]}", refs[lane], "--", p).strip()
            detail.append(f"differs  {p}  ({kind(p)}; lane {last(refs[lane], p)}, {branch} {last(head, p)}, {'an older version of the lane' if old else 'a version the lane never had'})")
        detail += [f"only in {branch}  {p}  ({kind(p)}; {last(head, p)})" for p in extra]
    print(f"# Lanes against {branch} {head[:7]}\n\nCommitted files only. MISSING counts for the exit status, except documents.\n")
    print("| lane | head | border | own commits after it | files | missing .go | missing fixtures | missing .md | of these left out | differing .go | differing fixtures | differing .md | only in " + branch + " |\n|" + "---|" * 13)
    for row in summary: print("| " + " | ".join(map(str, row)) + " |")
    other = sorted(set(refs) - set(OWN))
    if other: print("\nBranches that are no lane of CONTRACT.md, not compared: " + ", ".join(f"lane/{x} {refs[x][:7]}" for x in other))
    print("\n".join(detail))
    now = sources(head); taken = dict(now)
    for lane in OWN: taken.update({p: t for p, t in sources(refs[lane]).items() if owner(p) == lane})
    double, later = twice(now), twice(taken)
    show = lambda d: [f"TWICE  {name}  ({where}, package {pkg}): {', '.join(v)}" for (where, pkg, name), v in sorted(d.items())] or ["none"]
    print(f"\n## Names declared twice in {branch} {head[:7]}, {len(now)} .go files\n\n" + "\n".join(show(double)))
    print(f"\n## Names that would also be declared twice with every lane's present .go files\n\n" + "\n".join(show({k: v for k, v in later.items() if k not in double})))
    print(f"\n{lacking} .go files or fixtures are missing, {left} of them left out; {len(double)} names are declared twice")
    return 1 if lacking or double else 0


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3): print(__doc__, file=sys.stderr); raise SystemExit(2)
    raise SystemExit(main(*sys.argv[1:]))
