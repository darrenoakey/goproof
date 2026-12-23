"""Which registry keys the shared front end needs for the upstream files, and which nobody has.

Reads only; writes KEYS.md and, next to it, FIRST_RUN.txt. Standard library only. About a minute.

  python3 -I keys.py NATIVE OUT_MD [LANE=COMMIT .. | all=BRANCH]

all=BRANCH reads every lane's files from that one branch, as they would be built.

NATIVE holds the lane-* worktrees and upstream/. Nothing is compiled or run: what this
says about a file is a PREDICTION from the sources, not a verdict. KEYS.md says how.
"""
import collections, hashlib, io, json, pathlib, re, subprocess, sys, tarfile

OWNER = {"fe": "frontend", "abs": "abstraction", "coll": "collections", "flow": "flow", "heap": "heap", "ty": "types", "th": "solver"}
FRONT = "internal/nativegobra/front"
TOK = re.compile(r'''(?P<ws>[ \t\r]+)|(?P<nl>\n)|(?P<com>//[^\n]*|/\*.*?\*/)|(?P<string>`[^`]*`|"(?:\\.|[^"\\\n])*")
 |(?P<rune>'(?:\\[^\n][0-9a-fA-F]*|[^'\\\n])')
 |(?P<num>0[xX][0-9a-fA-F_]+|0[bB][\d_]+|0[oO][\d_]+|\d[\d_]*(?:\.(?!\.)(?:\d[\d_]*)?)?(?:[eE][+-]?\d+)?i?|\.\d[\d_]*(?:[eE][+-]?\d+)?i?)
 |(?P<id>[^\W\d]\w*)
 |(?P<op>==>|===|!==|--\*|<<=|>>=|&\^=|\.\.\.|\.\.|&&|\|\||<-|\+\+|--|==|!=|<=|>=|:=|:\||\+=|-=|\*=|/=|%=|&=|\|=|\^=|<<|>>|&\^|.)''', re.S | re.X)
Tok = collections.namedtuple("Tok", "kind lit line")


class Stop(Exception):
    """What the parser cannot read. line is set if it is a syntax error of Gobra's (feReject)."""
    line = None


# ---------------------------------------------------------------- the Go sources

class Sources:
    """Each raw_PREFIX_*.go file as the lane that owns the prefix has committed it."""
    def __init__(self, native, pins=None):
        self.files, self.read, pins = {}, {}, dict(pins or {})
        self.branch = pins.pop("all", None)
        if self.branch and pins: raise SystemExit("all=BRANCH goes with no other commit")
        trees = [d for d in sorted(native.glob("lane-*")) if (d / FRONT).is_dir()]
        for d in trees[:1] if self.branch else trees:
            lane = None if self.branch else d.name[5:]
            git = lambda *a: subprocess.run(["git", "-C", str(d), *a], capture_output=True, check=True).stdout
            head = git("rev-parse", "--short", (self.branch or pins.pop(lane, "HEAD")) + "^{commit}").decode().strip()
            tar = tarfile.open(fileobj=io.BytesIO(git("archive", head, FRONT)))
            for m in tar:
                name = m.name.rsplit("/", 1)[-1]; pre = re.match(r"raw_([a-z]+)_", name)
                if not pre or not name.endswith(".go") or name.endswith("_test.go"): continue
                own = OWNER.get(pre[1])
                if lane and own not in (lane, None): continue
                text = tar.extractfile(m).read().decode()
                if own is None and re.search(r"^\s*feAdd(Typing|Lowering)\(\"", text, re.M): raise SystemExit(f"{d.name}/{name} registers keys, but no lane owns its prefix")
                if own: self.files[name] = (own, text); self.read[own] = head
        if pins: raise SystemExit(f"no worktree for {', '.join(pins)}")
        self.registry, self.check = self.of("raw_fe_registry.go"), self.of("raw_fe_check.go")

    def of(self, name):
        if name not in self.files: raise SystemExit(f"{name} is in no worktree of its owner")
        return self.files[name][1]

    def cite(self, name, pattern):
        """A fact that this script states by hand holds only while the source has this text."""
        if not re.search(pattern, self.of(name), re.S): raise SystemExit(f"{name} has no {pattern!r}: read it again and correct keys.py")

    def has(self, name, text):
        if name == "raw_package_check.go": return True  # no lane file; the divergences are pinned by a test
        return name in self.files and text in self.files[name][1]

    def table(self, name, var):
        """The entries "key": .. of a Go map or list literal."""
        m = re.search(r"\n(?:var )?" + var + r" = [^\n]*\{(.*?)\n\}", self.of(name), re.S)
        if not m: raise SystemExit(f"{name}: no table {var}")
        return m[1]


def go_tokens(src):
    return [Tok(m.lastgroup, m.group(), src.count("\n", 0, m.start()) + 1) for m in TOK.finditer(src) if m.lastgroup not in ("ws", "nl", "com")]


GO_OPS = {"MUL": "*", "QUO": "/", "REM": "%", "ADD": "+", "SUB": "-", "AND": "&", "OR": "|", "XOR": "^", "SHL": "<<", "SHR": ">>", "AND_NOT": "&^",
          "LAND": "&&", "LOR": "||", "EQL": "==", "NEQ": "!=", "LSS": "<", "LEQ": "<=", "GTR": ">", "GEQ": ">="}  # token.Token.String


def built(name, src, T, var, close, entries, call):
    """The keys of a map that is made in steps in the function around T[call]: var := map[..]..{..},
    then loops `for _, x := range []string{..} {`, also nested, whose bodies have nothing but such
    loops and var[KEY] = NAME, KEY a sum of strings and loop variables. A loop may also be over
    []token.Token{token.MUL, ..}; its variable is op.String() in a key. Every mention of var has to be
    one of these, the definition, or the one in the registration; anything else stops the script."""
    def stop(i, why): raise SystemExit(f"{name}:{T[i].line}: {why}, so the keys of {var} cannot be read")
    def text(i):
        if T[i].kind != "string" or "\\" in T[i].lit: stop(i, "a string was expected")
        return T[i].lit[1:-1]
    start = next((i for i in range(call, -1, -1) if T[i].lit == "func" and T[i + 1].kind == "id" and T[i + 2].lit == "("), None)
    if start is None: stop(call, "a registration outside a function")
    top = close(start + 2) + 1
    if T[top].lit != "{": stop(start, "a function with results")
    end, seen, out = close(top), set(), []
    def loop(i, env):
        """The loop at T[i]; gives the index after it."""
        lits = [t.lit for t in T[i:i + 12]]
        if lits[:3] != ["for", "_", ","] or lits[4:8] != [":=", "range", "[", "]"]: stop(i, "a statement that is no loop over a list")
        if lits[8:10] == ["string", "{"]: first, ops = i + 9, False
        elif lits[8:12] == ["token", ".", "Token", "{"]: first, ops = i + 11, True
        else: stop(i, "a loop over a list of neither strings nor tokens")
        x, last = T[i + 3].lit, close(first)
        if x == var or x in env: stop(i + 3, "a loop variable that hides another name")
        if ops:
            values = []
            for j in range(first + 1, last, 4):  # token . NAME ,
                if [t.lit for t in T[j:j + 2]] != ["token", "."] or T[j + 2].lit not in GO_OPS or j + 3 < last and T[j + 3].lit != ",": stop(j, "an operator was expected")
                values.append(GO_OPS[T[j + 2].lit])
        else: values = [text(j) for j in range(first + 1, last) if T[j].lit != ","]
        if T[last + 1].lit != "{": stop(last, "a loop body was expected")
        after = close(last + 1)
        for v in values or [None]:
            inner = {**env, x: (v or "", ops)}
            j = last + 2
            while j < after:
                if T[j].lit == var and T[j + 1].lit == "[":
                    k = close(j + 1); key = ""; n = j + 2
                    while True:
                        if T[n].kind == "id":
                            if T[n].lit not in inner: stop(n, "a key with a name that is no loop variable")
                            value, op = inner[T[n].lit]; key += value
                            if op != ([t.lit for t in T[n + 1:n + 5]] == [".", "String", "(", ")"]): stop(n, "a token without String(), or a string with it")
                            n += 5 if op else 1
                        else: key += text(n); n += 1
                        if n == k: break
                        if T[n].lit != "+": stop(n, "a key that is no sum")
                        n += 1
                    if T[k + 1].lit != "=" or T[k + 2].kind != "id" or T[k + 3].lit in (".", "(", "[", "{") : stop(j, "a value that is not one name")
                    seen.add(j)
                    if v is not None: out.append((key, T[j].line))
                    j = k + 3
                else: j = loop(j, inner)
        return after + 1
    i = top + 1
    defined = False
    while i < end:
        if T[i].lit == var and T[i + 1].lit == ":=" and T[i + 2].lit == "map" and not defined:
            defined = True; seen.add(i)
            j = i + 3
            while T[j].lit != "{": j = close(j) + 1 if T[j].lit in ("(", "[") else j + 1
            for k, _, _ in entries(j + 1, close(j)):
                if len(k) != 1: stop(j, "a key that is not one string")
                out.append((text(T.index(k[0], j)), k[0].line))
            i = close(j) + 1
        elif T[i].lit == "for" and any(t.lit == var for t in T[i:close(next(j for j in range(i, end) if T[j].lit == "{" and T[j - 1].lit not in ("string", "Token"))) + 1]):
            if not defined: stop(i, "a loop before the definition")
            i = loop(i, {})
        elif i == call: i = close(i + 1) + 1
        else: i = close(i) + 1 if T[i].kind == "op" and T[i].lit in ("(", "[", "{") else i + 1
    used = [j for j in range(call, close(call + 1)) if T[j].lit == var and T[j].kind == "id"]
    for j in range(top, end):
        if T[j].kind == "id" and T[j].lit == var and j not in seen and j not in used: stop(j, f"another use of {var}")
    if not defined or len(used) != 1: stop(call, f"{var} is not defined once and used once here")
    return out


def registrations(S):
    """(what, lane, space, key, file:line) for every key; the hooks of each lane."""
    out, hooks = [], collections.defaultdict(set)
    consts = collections.defaultdict(dict)
    for name, (lane, src) in S.files.items():
        for m in re.finditer(r'^\s*(?:const\s+)?(\w+)\s*=\s*"([^"\n]*)"', src, re.M): consts[lane][m[1]] = m[2]
    for name, (lane, src) in S.files.items():
        if name not in ("raw_fe_registry.go", "raw_fe_lower.go") and re.search(r"\b(feTypes|feExprs|feStmts|feLanes|feLowerings\.\w+)\[[^\]]*\]\s*=[^=]", src):
            raise SystemExit(f"{name} writes the registry without feAddTyping or feAddLowering")
        T = go_tokens(src)
        def close(i):
            d = 0
            while True:
                if T[i].lit in ("(", "[", "{") and T[i].kind == "op": d += 1
                if T[i].lit in (")", "]", "}") and T[i].kind == "op":
                    d -= 1
                    if d == 0: return i
                i += 1
        def entries(a, b):
            """key tokens, value start, value end for the entries of T[a:b]."""
            i = a
            while i < b:
                k = i
                while T[i].lit != ":": i = close(i) + 1 if T[i].lit in ("(", "[", "{") else i + 1
                v = i = i + 1
                while i < b and T[i].lit != ",": i = close(i) + 1 if T[i].lit in ("(", "[", "{") and T[i].kind == "op" else i + 1
                yield T[k:v - 1], v, i
                i += 1
        for i, t in enumerate(T):
            if t.lit not in ("feAddTyping", "feAddLowering") or T[i + 1].lit != "(" or T[i - 1].lit == "func": continue
            if T[i + 2].kind != "string" or T[i + 4].lit not in ("feTyping", "feLowering"): raise SystemExit(f"{name}:{t.line}: a registration this script cannot read")
            what, by = "typing" if t.lit == "feAddTyping" else "lowering", lane  # the owner of the file; solver registers under names of its own
            for key, a, b in entries(i + 6, close(i + 5)):
                field = key[0].lit
                hooks[what].add((by, field))
                if field[0].isupper() and T[a].lit == "map":
                    j = next(j for j in range(a, b) if T[j].lit == "{")
                    for k, x, y in entries(j + 1, close(j)):
                        text = "".join(consts[lane].get(z.lit, "\0") if z.kind == "id" else z.lit.strip('"`') for z in k if z.lit != "+")
                        if "\0" in text: raise SystemExit(f"{name}:{k[0].line}: a key this script cannot read")
                        if field == "Members" and T[x].lit != "true": continue
                        out.append((what, by, field, text, f"{name}:{k[0].line}"))
                elif field in ("Types", "Exprs", "Stmts", "Values", "Inhale", "Exhale", "Fresh", "Zero", "Writes", "Makes", "Several", "Convert") and b == a + 1 and T[a].kind == "id":
                    for k, line in built(name, src, T, T[a].lit, close, entries, i): out.append((what, by, field, k, f"{name}:{line}"))
                elif field in ("Types", "Exprs", "Stmts", "Values", "Inhale", "Exhale", "Fresh", "Zero", "Writes", "Members", "Makes", "Several", "Convert"):
                    raise SystemExit(f"{name}:{key[0].line}: {field} is not a map literal, so its keys cannot be read")
    return out, hooks


# ---------------------------------------------------------------- the parser: raw_fe_lex.go, raw_fe_parse.go, raw_fe_expr.go, raw_fe_stmt.go

class N:
    """A node. k is the go/ast name, or Form, FStmt, Member; other fields as in Go."""
    def __init__(self, k, line, **a): self.k, self.line, self.t = k, line, None; self.__dict__.update(a)
    def __getattr__(self, name):
        if name.startswith("__"): raise AttributeError(name)
        return None


class Grammar:
    def __init__(self, S):
        self.words = {m[1]: m[2] == "true" for m in re.finditer(r'"([\w]+)": (true|false)', S.table("raw_fe_lex.go", "feKeywords"))}
        self.prec = {m[1]: int(m[2]) for m in re.finditer(r'"([^"]+)": \{(\d+), token\.\w+\}', S.table("raw_fe_expr.go", "feBinaries"))}
        self.gobra = {m[1] for m in re.finditer(r'"([^"]+)": \{\d+, token\.ILLEGAL\}', S.table("raw_fe_expr.go", "feBinaries"))}
        self.more = S.has("raw_fe_stmt.go", "p.f.more[over]")  # a third range variable is a type error, not a refusal
        if len(self.words) < 80 or len(self.prec) < 30: raise SystemExit("the tables of the parser were not read")

    def lex(self, src):
        out, line, semi = [], 1, False
        def newline():
            nonlocal semi
            if semi and out:
                k = out[-1].kind
                if not (k in self.words and not self.words[k] or k in ("?", "#")): out.append(Tok(";", "\n", line))
            semi = False
        end = 0
        for m in TOK.finditer(src):
            g, t = m.lastgroup, m.group()
            touch, end = end == m.start(), m.end()
            if g == "nl": newline(); line += 1; continue
            if g == "com":
                if "\n" in t: newline(); line += t.count("\n")
                continue
            if g == "ws": continue
            if g == "id":
                if touch and out and out[-1].kind == "#" and t in ("lhs", "backend"): out[-1] = Tok("#" + t, t, line)
                elif t in self.words or t in GO_WORDS: out.append(Tok(t, t, line))
                else: out.append(Tok("name", t, line))
                semi = t not in GO_WORDS or t in ("break", "continue", "fallthrough", "return")
            elif g == "num":
                k = "imaginary" if t.endswith("i") and not t.startswith("0x") else "int" if re.fullmatch(r"0[xX][\w]+|0[bB]\w+|0[oO]\w+|[\d_]+", t) else "float"
                out.append(Tok(k, t, line)); semi = True
            elif g in ("string", "rune"): out.append(Tok(g, t, line)); semi = True; line += t.count("\n")
            else:
                if t in ("$", "\\", "~", "`", '"', "'"): raise Stop(f"illegal character at line {line}")
                out.append(Tok(t, t, line))
                if t not in ("?", "@", "#"): semi = t in (")", "]", "}", "++", "--")
        newline()
        return out + [Tok("", "", line)] * 3


GO_WORDS = set("break case chan const continue default defer else fallthrough for func go goto if import interface map package range return select struct switch type var".split())
SPEC = ("requires", "ensures", "preserves", "decreases", "pure", "trusted", "opaque", "mayInit", "opensInvariants", "atomic", "#backend")
ASSIGN = "= := += -= *= /= %= &= |= ^= <<= >>= &^=".split()


def unparen(e):
    while e is not None and e.k == "ParenExpr": e = e.X
    return e


class Parser:
    def __init__(self, G, src):
        self.G, self.ts, self.i, self.level, self.bare, self.pattern, self.shared, self.doubt, self.late = G, G.lex(src), 0, 0, False, False, [], False, None
    @property
    def tok(self): return self.ts[self.i]
    @property
    def line(self): return self.tok.line
    def at(self, *ks): return self.tok.kind in ks
    def peek(self, n, *ks): return self.ts[min(self.i + n, len(self.ts) - 1)].kind in ks
    def next(self): self.i += 1; return self.ts[self.i - 1]
    def got(self, k):
        if self.at(k) and k: self.i += 1; return True
        return False
    def want(self, k):
        l = self.line
        if not self.got(k): self.refuse(f"expected {k!r}")
        return l
    def refuse(self, what): raise Stop(f"{what}, found {self.tok.lit!r} at line {self.line}")
    def reject(self, what):
        e = Stop(f"{what}, found {self.tok.lit!r} at line {self.line}")
        if not self.doubt: e.line = self.line
        raise e
    def relminus(self):
        """rel(e, -n): moves to the sign if that is what comes after the first operand."""
        at = self.i; self.want("("); self.inside(self.expr)
        if self.got(",") and self.at("-"): return True
        self.i = at; return False
    def closing(self): return self.at(")", "]", "}")
    def file(self):
        """parseGobra: a digit or a name after a number is a syntax error wherever the rest stops."""
        number = None
        if not any(t.kind == "#backend" for t in self.ts):
            for a, b in zip(self.ts, self.ts[1:]):
                if a.kind == "int" and re.match(r"0[bB].*[2-9]|0[oO].*[89]|0[0-9_]*[89]", a.lit): number = a; break
                if a.kind == "int" and b.kind in ("name", "int"): number = b; break
        def fail(what, line): e = Stop(f"{what} at line {line}"); e.line = line; raise e
        try: tree = self.source()
        except Stop as e:
            if number and number.line <= (e.line or self.line): fail("a digit or a name after a number", number.line)
            raise
        if number: fail("a digit or a name after a number", number.line)
        if self.late: fail("a receiver of a predeclared type", self.late)
        return tree
    def sep(self):
        if not self.got(";") and not self.at("}", ")", ""): self.refuse("expected the end of the line")
    def inside(self, f):
        old = self.level, self.bare; self.level, self.bare = 1, False
        x = f(); self.level, self.bare = old; return x
    def control(self, f):
        old, self.level = self.level, -1
        x = f(); self.level = old; return x
    def name(self):
        if not self.at("name"): self.refuse("expected a name")
        t = self.next(); return N("Ident", t.line, Name=t.lit)
    def declared(self):
        x = self.name()
        if self.at("@"): self.next(); x.shared = True; self.shared.append(x)
        return x
    def list(self, end, one):
        out = []
        while not self.at(end):
            out.append(one())
            if not self.got(","): break
        return out

    def source(self):
        f = N("File", 1, Decls=[])
        while self.at("dup", "pkgInvariant"):
            l = self.line; self.got("dup"); self.want("pkgInvariant")
            f.Decls.append(N("Member", l, Op="pkgInvariant", Body=self.expr())); self.sep()
        self.want("package"); f.Name = self.name().Name; self.sep()
        while self.at("friendPkg"):
            l = self.next().line; path = self.literal()
            f.Decls.append(N("Member", l, Op="friendPkg", Types=[path], Body=self.expr())); self.sep()
        while self.at("import", "importRequires"): self.imports(f)
        while not self.at(""):
            self.doubt = False
            if self.at("name") and self.peek(1, "name"): self.next(); self.reject("expected implements")
            f.Decls.append(self.member()); self.sep()
        return f

    def imports(self, f):
        pre = []
        def required():
            while self.at("importRequires"): pre.append(self.next().line); self.expr(); self.sep()
        required(); l = self.want("import"); names = []
        def one():
            required(); alias = None
            if self.at("."): self.next(); alias = "."
            elif self.at("name"): alias = self.name().Name
            if not self.at("string"): self.refuse("expected an import path")
            t = self.next(); names.append((alias, t.lit[1:-1], t.line))
        if self.got("("):
            while not self.at(")"): one(); self.sep()
            self.want(")")
        else: one()
        f.Decls.append(N("GenDecl", l, Tok="import", Specs=[], names=names))
        if pre: f.Decls.append(N("Member", pre[0], Op="importRequires"))
        self.sep()

    def member(self):
        ghost = self.got("ghost")
        if self.at("const", "var", "type"):
            d = self.declaration()
            for s in d.Specs: s.ghost = ghost
            return d
        if self.at("func", *SPEC): d = self.function(); d.ghost = ghost; return d
        if ghost: self.refuse("expected a member after ghost")
        if self.at("pred"):
            m = N("Member", self.next().line, Op="pred")
            if self.at("("): m.Recv = self.receiver()
            m.Name = self.name(); m.Args = self.params()
            if self.got("{"): m.Body = self.inside(self.expr); self.got(";"); self.want("}")
            return m
        m = N("Member", self.line, Op="implements", Types=[self.typ()], Aliases=[], Methods=[])
        self.want("implements"); m.Types.append(self.typ())
        if self.got("{"):
            while not self.at("}"):
                if self.got("pred"): a = self.name(); self.want(":="); m.Aliases.append((a, self.expr())); self.sep(); continue
                s = N("Spec", self.line, clauses=[], measures=[], flags=["pure"] if self.got("pure") else [])
                late = self.late
                d = N("FuncDecl", self.line, Recv=self.receiver(), Name=self.name(), spec=s, Type=N("FuncType", self.line))
                self.late = late; self.signature(d.Type)
                if self.at("{"): d.Body = self.body()
                m.Methods.append(d); self.sep()
            self.want("}")
        return m

    def function(self):
        s = self.spec(); self.noinv(s)
        d = N("FuncDecl", self.want("func"), spec=s)
        d.Type = N("FuncType", d.line)
        if self.at("("): d.Recv = self.receiver()
        d.Name = self.name(); self.signature(d.Type)
        if self.at("{"): d.Body = self.body()
        return d
    def receiver(self):
        self.want("("); f = N("Field", self.line, Names=[])
        if self.at("name") and not self.peek(1, ")", ",", "."): f.Names = [self.declared()]
        f.Type = self.typ(); self.got(","); self.want(")"); t = unparen(f.Type)
        if t.k == "StarExpr": t = unparen(t.X)
        elif t.Op == "gpointer": t = unparen(t.Args[0])
        if not self.late and not (t.k == "Ident" and t.Name not in BASIC or t.k == "SelectorExpr"): self.late = f.Type.line
        return [f]
    def signature(self, t):
        t.Params, t.Results = self.params(), []
        if self.at("("): t.Results = self.params()
        elif self.typestart(): t.Results = [N("Field", self.line, Names=[], Type=self.typ())]
    def variadic(self):
        if self.at("..."): l = self.next().line; return N("Ellipsis", l, Elt=self.typ())
        return self.typ()
    def params(self):
        self.want("(")
        def one():
            g = self.got("ghost")
            if self.at("name") and not self.peek(1, ")", ",", "."): return g, self.name(), self.variadic()
            return g, None, self.variadic()
        es = self.inside(lambda: self.list(")", one)); self.want(")")
        named, out, group = any(n for _, n, _ in es), [], []
        def flush():
            out.extend(N("Field", t.line, Names=[], Type=t, ghost=g) for g, t in group); group.clear()
        for g, n, t in es:
            if g: flush()
            if n is None:
                group.append((g, t))
                if not named or t.k != "Ident": flush()
                continue
            out.append(N("Field", n.line, Names=[x for _, x in group] + [n], Type=t, ghost=g or any(y for y, _ in group))); group.clear()
        flush()
        return out
    def body(self):
        b, old = N("BlockStmt", self.want("{"), List=[]), self.level
        self.level = 0
        if self.at("share"):
            s = N("FStmt", self.next().line, Op="share", Args=[], Body=[])
            while True:
                x = self.name(); s.Args.append(x); self.shared.append(x)
                if not self.got(","): break
            b.List.append(s); b.share = [x.Name for x in s.Args]; self.sep()
        b.List += self.stmts("}"); self.level = old; self.want("}"); return b

    def spec(self):
        s = N("Spec", self.line, clauses=[], measures=[], flags=[])
        while True:
            t = self.tok.kind
            if t in ("requires", "ensures", "preserves", "invariant"):
                l = self.next().line; s.clauses.append((t, l, self.expr())); self.want(";"); continue
            if t == "decreases":
                m = N("Measure", self.next().line, tuple=[])
                if not self.at(";", "if", "{", "for"):
                    m.tuple = self.exprs()
                    if len(m.tuple) == 1 and m.tuple[0].Name == "_": m.tuple, m.wildcard = [], True
                if self.got("if"): m.cond = self.expr()
                s.measures.append(m); self.want(";"); continue
            if t == "#backend":
                self.next(); self.want("["); d = 1
                while d:
                    k = self.next().kind; d += (k == "[") - (k == "]")
                    if not k: self.refuse("unfinished backend annotation")
                s.flags.append(t); self.want(";"); continue
            if t not in SPEC: return s
            s.flags.append(t); self.next()
            if not self.got(";") and t not in ("pure", "atomic"): self.refuse("expected the end of the line")
    def noinv(self, s):
        if any(k == "invariant" for k, _, _ in s.clauses): self.refuse("an invariant needs a loop")

    def declaration(self):
        t = self.next(); d = N("GenDecl", t.line, Tok=t.kind, Specs=[])
        def one():
            l = self.line
            if t.kind == "type":
                n = self.name(); alias = self.got("="); return N("TypeSpec", l, Name=n, alias=alias, Type=self.typ())
            get = self.declared if t.kind == "var" else self.name
            s = N("ValueSpec", l, Names=[get()], Values=[])
            while self.got(","): s.Names.append(get())
            if t.kind == "var":
                if not self.at("="): s.Type = self.typ()
            elif not self.at(";", ")", "}", "", "="):
                s.Type = self.typ()
                if not self.at("="): self.refuse("expected a value")
            if self.got("="): s.Values = self.exprs()
            elif t.kind == "const" and not s.Type: s.like = next((b for b in reversed(d.Specs) if not b.like and (b.Type or b.Values)), None)
            return s
        if self.got("("):
            d.paren = True
            while not self.at(")"): d.Specs.append(one()); self.sep()
            self.want(")")
        else: d.Specs.append(one())
        return d

    def typestart(self):
        if self.at("name", "*", "(", "struct", "interface", "map", "chan", "func", "<-", "pred", "gpointer", "dict", "option", "domain", "adt", "["): return True
        if self.at("seq", "set", "mset"): return self.peek(1, "[")
        return self.at("ghost") and self.peek(1, "struct", "[")
    def boxed(self):
        self.want("["); t = self.inside(self.typ); self.want("]"); return t
    def typ(self):
        l, k = self.line, self.tok.kind
        if k == "name":
            t = self.name()
            if self.got("."): t = N("SelectorExpr", l, X=t, Sel=self.name())
            return t
        if k == "(": self.next(); t = N("ParenExpr", l, X=self.inside(self.typ)); self.want(")"); return t
        if k == "*": self.next(); return N("StarExpr", l, X=self.typ())
        if k == "[":
            self.next()
            if self.got("]"): return N("ArrayType", l, Elt=self.typ())
            if self.at("..."): self.reject("expected an array length")
            n = self.inside(self.expr)
            self.want("]"); return N("ArrayType", l, Len=n, Elt=self.typ())
        if k == "map": self.next(); a = self.boxed(); return N("MapType", l, Key=a, Value=self.typ())
        if k == "chan": self.next(); self.got("<-"); return N("ChanType", l, Value=self.typ())
        if k == "<-": self.next(); self.want("chan"); return N("ChanType", l, Value=self.typ())
        if k == "func": self.next(); t = N("FuncType", l); self.signature(t); return t
        if k == "struct": return self.structure()
        if k == "interface":
            t = N("InterfaceType", self.next().line, Methods=[]); self.want("{")
            while not self.at("}"):
                f = N("Field", self.line, Names=[])
                if self.got("pred"):
                    f.Names = [self.name()]; f.Type = N("Form", f.line, Op="predicate", Args=[], Type=N("FuncType", f.line, Params=self.params(), Results=[]))
                else:
                    f.ghost = self.got("ghost"); s = self.spec()
                    if not f.ghost and not s.clauses and not s.measures and not s.flags and self.at("name") and not self.peek(1, "("): f.Type = self.typ()
                    else: f.Names = [self.name()]; f.Type = N("FuncType", f.line); self.signature(f.Type); f.spec = s
                t.Methods.append(f); self.sep()
            self.want("}"); return t
        if k in ("seq", "set", "mset", "option", "gpointer"): self.next(); return N("Form", l, Op=k, Args=[self.boxed()])
        if k == "dict": self.next(); a = self.boxed(); return N("Form", l, Op=k, Args=[a, self.typ()])
        if k == "ghost":
            self.next()
            if self.at("struct"): return N("Form", l, Op="ghost struct", Args=[self.structure()])
            self.want("["); self.want("]"); return N("Form", l, Op="ghost slice", Args=[self.typ()])
        if k == "pred": self.next(); self.want("("); a = self.inside(lambda: self.list(")", self.typ)); self.want(")"); return N("Form", l, Op=k, Args=a)
        if k == "domain":
            self.next(); self.want("{"); cs = []
            while not self.at("}"):
                c = N("DomainClause", self.line)
                if self.got("axiom"): self.want("{"); c.axiom = self.inside(self.expr); self.got(";"); self.want("}")
                else: self.want("func"); c.Name = self.name(); c.Type = N("FuncType", c.line); self.signature(c.Type)
                cs.append(c); self.sep()
            self.want("}"); return N("Form", l, Op=k, Args=[], domain=cs)
        if k == "adt":
            self.next(); self.want("{"); cs = []
            while not self.at("}"):
                c = N("AdtClause", self.line, Name=self.name(), Fields=[]); self.want("{")
                while not self.at("}"): c.Fields.append(self.field()); self.sep()
                self.want("}"); cs.append(c); self.sep()
            self.want("}"); return N("Form", l, Op=k, Args=[], adt=cs)
        if self.closing(): self.reject("expected a type")
        self.refuse("expected a type")
    def field(self):
        f = N("Field", self.line, Names=[])
        if self.at("name") and not self.peek(1, ";", "}", ".", "string"):
            f.Names = [self.name()]
            while self.got(","): f.Names.append(self.name())
        f.Type = self.typ(); return f
    def structure(self):
        t = N("StructType", self.want("struct"), Fields=[]); self.want("{")
        while not self.at("}"):
            g = self.at("ghost") and not self.peek(1, "struct", "[")
            if g: self.next()
            f = self.field(); f.ghost = g
            if self.at("string"): self.next()
            t.Fields.append(f); self.sep()
        self.want("}"); return t

    def exprs(self):
        out = [self.expr()]
        while self.got(","): out.append(self.expr())
        return out
    def expr(self): return self.binary(1)
    def binary(self, least):
        x = self.unary()
        while True:
            op, l = self.tok.kind, self.line
            p = self.G.prec.get(op)
            if p is None or p < least or op == "++" and self.peek(1, ";", "{", "}", ")", ""): return x
            self.next()
            if op == "?":
                yes = self.inside(self.expr); self.want(":"); x = N("Form", x.line, Op="?:", Args=[x, yes, self.binary(1)])
            elif op == "implements": u = self.use(self.level >= 0); x = N("Form", x.line, Op=op, Args=[x], use=u)
            elif op == "==>": x = N("Form", x.line, Op=op, Args=[x, self.binary(p)])
            elif op in self.G.gobra: x = N("Form", x.line, Op=op, Args=[x, self.binary(p + 1)])
            else: x = N("BinaryExpr", x.line, Op=op, X=x, Y=self.binary(p + 1))
    def use(self, params):
        u = N("SpecUse", self.line, fn=self.name(), params=[])
        if self.got("."): u.fn = N("SelectorExpr", u.line, X=u.fn, Sel=self.name())
        if self.at("{"):
            if params: u.params = self.elements()
            else: self.doubt = True
            if self.at("name"): self.reject("expected ::")
        return u
    def unary(self):
        l, k = self.line, self.tok.kind
        if k == "*": self.next(); return N("StarExpr", l, X=self.unary())
        if k in ("+", "-", "!", "^", "&", "<-") and not (k == "<-" and self.peek(1, "chan")): self.next(); return N("UnaryExpr", l, Op=k, X=self.unary())
        if k in ("unfolding", "asserting"): self.next(); w = self.inside(self.expr); self.want("in"); return N("Form", l, Op=k, Args=[w, self.expr()])
        if k == "let":
            self.next(); names = [self.declared()]
            while self.got(","): names.append(self.declared())
            self.want(":="); a = self.inside(self.exprs); self.want("in"); return N("Form", l, Op=k, Args=a + [self.expr()], names=names)
        if k in ("forall", "exists"):
            self.next(); vs = []
            while not self.at(":"):
                v = N("Field", self.line, Names=[self.name()])
                while self.got(","): v.Names.append(self.name())
                v.Type = self.typ(); vs.append(v)
                if not self.got(","): break
            if not vs: self.refuse("expected a bound variable")
            self.want(":"); self.want(":"); ts = []
            while self.got("{"): ts += self.inside(self.exprs); self.want("}")
            return N("Form", l, Op=k, Args=[self.expr()], Vars=vs, triggers=ts)
        return self.postfix(self.operand())
    def literal(self):
        t = self.next()
        if t.kind not in ("int", "float", "imaginary", "rune", "string"): self.i -= 1; self.refuse("expected a literal")
        return N("BasicLit", t.line, Kind=t.kind, Value=t.lit)
    def args(self, least, most):
        self.want("("); a = self.inside(lambda: [] if self.at(")") else self.exprs()); self.want(")")
        if not least <= len(a) <= most: self.refuse("wrong number of operands")
        return a
    def operand(self):
        l, k = self.line, self.tok.kind
        if k == "name":
            x = self.name()
            if self.at("@"): self.next(); x.shared = True; self.shared.append(x)
            return x
        if k in ("true", "false", "nil"): self.next(); return N("Ident", l, Name=k)
        if k in ("int", "float", "imaginary", "rune", "string"): return self.literal()
        if k == "(": self.next(); x = N("ParenExpr", l, X=self.inside(self.expr)); self.want(")"); return x
        if k == "?" and self.pattern: self.next(); return N("Form", l, Op="?name", Args=[self.name()])
        if k == "func" or k in SPEC:
            s = self.spec(); self.noinv(s); t = N("FuncType", self.want("func")); n = self.name() if self.at("name") else None
            doubt, self.doubt = self.doubt, True; self.signature(t); self.doubt = doubt or not self.at("{") and bool(t.Results)
            if not self.at("{"):
                if n or s.clauses or s.measures or s.flags: self.refuse("expected a function body")
                return t
            return N("Form", l, Op="func", Args=[], closure=N("FuncDecl", l, Name=n, Type=t, spec=s, Body=self.body()))
        if k in ("len", "cap", "new", "make") and self.peek(1, "("): self.next(); return N("Ident", l, Name=k)
        if k == "old":
            self.next(); lab = None
            if self.got("["): lab = self.next().lit; self.want("]")
            return N("Form", l, Op=k, Args=self.args(1, 1), label=lab)
        if k in ("before", "some", "get", "typeOf", "isComparable", "low"): self.next(); return N("Form", l, Op=k, Args=self.args(1, 1))
        if k == "lowContext": self.next(); self.args(0, 0); return N("Form", l, Op=k, Args=[])
        if k == "acc": self.next(); return N("Form", l, Op=k, Args=self.args(1, 2))
        if k == "rel":
            self.next()
            if any(a.kind == "," and b.kind == "-" for a, b in zip(self.ts[self.i:self.i + 40], self.ts[self.i + 1:])) and self.relminus(): self.reject("expected an integer")
            return N("Form", l, Op=k, Args=self.args(2, 2))
        if k == "range": self.next(); return N("Form", l, Op="range of", Args=self.args(1, 1))
        if k == "domain" and self.peek(1, "("): self.next(); return N("Form", l, Op="domain of", Args=self.args(1, 1))
        if k in ("writePerm", "noPerm"): self.next(); return N("Form", l, Op=k, Args=[])
        if k in ("none", "type"): self.next(); return N("Form", l, Op=k, Args=[], Type=self.boxed())
        if k == "match":
            self.next(); on = self.control(self.expr); self.want("{"); cs = []
            while not self.at("}"): c = self.case(); c.value = self.inside(self.expr); cs.append(c); self.sep()
            self.want("}"); return N("Form", l, Op=k, Args=[on], cases=cs)
        if k == "reveal":
            self.next(); x = self.postfix(self.operand())
            if x.k == "CallExpr": return N("Form", l, Op=k, Args=[x])
            y, found = x, []  # reveal f(x).y: the one call that x selects from
            while y.k in ("CallExpr", "SelectorExpr", "IndexExpr", "SliceExpr"):
                z = y.Fun if y.k == "CallExpr" else y.X
                if z.k == "CallExpr": found.append(y)
                y = z
            if len(found) != 1: self.refuse("reveal needs a call")
            found[0].X = N("Form", l, Op=k, Args=[found[0].X]); return x
        if k in ("seq", "set", "mset", "dict"):
            if self.peek(1, "("): self.next(); return N("Form", l, Op="to " + k, Args=self.args(1, 1))
            if k != "dict" and self.peek(1, "["):
                self.next(); self.next()
                def two():
                    lo = self.expr(); return lo, self.expr() if self.got("..") else None
                lo, hi = self.inside(two); self.want("]")
                return N("Form", l, Op=k + " range", Args=[lo, hi]) if hi else N("Form", l, Op=k, Args=[lo])
        if k == "[" and self.peek(1, "...") and self.peek(2, "]"):
            self.next(); self.next(); self.next(); return N("ArrayType", l, Len=N("Ellipsis", l, open=True), Elt=self.typ())
        if self.typestart(): return self.typ()
        if self.closing(): self.reject("expected an expression")
        self.refuse("expected an expression")
    def case(self):
        c = N("MatchClause", self.line, body=[])
        if not self.got("default"):
            self.want("case"); old, self.pattern = self.pattern, True
            c.pattern = self.inside(self.expr); self.pattern = old
        self.want(":"); return c
    def elements(self):
        self.want("{")
        def element():
            if self.at("{"): l = self.line; return N("CompositeLit", l, Elts=self.elements())
            return self.expr()
        def one():
            e = element()
            if self.got(":"): e = N("KeyValueExpr", e.line, Key=e, Value=element())
            return e
        out = self.inside(lambda: self.list("}", one)); self.want("}"); return out
    def postfix(self, x):
        while True:
            l, k = self.line, self.tok.kind
            if k == ".":
                self.next()
                if not self.got("("): x = N("SelectorExpr", x.line, X=x, Sel=self.name()); continue
                if self.at("type") and self.peek(1, ")"): self.next(); t = None
                else: t = self.inside(self.typ)
                self.want(")"); x = N("TypeAssertExpr", x.line, X=x, Type=t)
            elif k == "[": self.next(); x = self.inside(lambda: self.index(x))
            elif k == "(":
                if self.bare: return x
                self.next(); c = N("CallExpr", x.line, Fun=x)
                def arg():
                    e = self.expr()
                    if self.got("..."): c.dots = True
                    return e
                c.Args = self.inside(lambda: self.list(")", arg)); self.want(")"); x = c
                if self.got("as"): x = N("Form", c.line, Op="as", Args=[c], use=self.use(self.level >= 0))
            elif k == "{":
                y = unparen(x)
                named = x.k in ("Ident", "SelectorExpr") or x.k == "ParenExpr" and y.k in ("Ident", "SelectorExpr")
                ok = named and y.Name not in ("true", "false", "nil") or x.k in ("ArrayType", "MapType", "StructType") or x.k == "Form" and x.Op in ("seq", "set", "mset", "dict", "option", "ghost struct", "ghost slice", "gpointer", "adt", "domain")
                if not ok or named and self.level < 0: self.doubt = self.doubt or bool(ok); return x
                x = N("CompositeLit", x.line, Type=x, Elts=self.elements())
            else: return x
    def index(self, x):
        a = None if self.at(":") else self.expr()
        if self.got("]"): return N("IndexExpr", x.line, X=x, Index=a)
        if self.got("="):
            args = [x, a, self.expr()]
            while self.got(","): args.append(self.expr()); self.want("="); args.append(self.expr())
            self.want("]"); return N("Form", x.line, Op="update", Args=args)
        self.want(":"); s = N("SliceExpr", x.line, X=x, Low=a)
        if not self.at("]", ":"): s.High = self.expr()
        if self.got(":"): s.Max = self.expr()
        self.want("]"); return s

    def stmts(self, *end):
        out = []
        while True:
            while self.got(";"): pass
            if self.at(*end): return out
            out.append(self.stmt()); self.sep()
    def block(self):
        old = self.level, self.bare; b = N("BlockStmt", self.want("{")); self.level, self.bare = 0, False
        b.List = self.stmts("}"); self.level, self.bare = old; self.want("}"); return b
    def round(self):
        self.want("("); old, self.level = self.level, 0; out = self.stmts(")"); self.level = old; self.want(")"); return out
    def stmt(self):
        l, k = self.line, self.tok.kind
        F = lambda op, args=(), body=(), **a: N("FStmt", l, Op=op, Args=list(args), Body=list(body), **a)
        if k == "{": return self.block()
        if k in ("const", "type"): return N("DeclStmt", l, Decl=self.declaration())
        if k == "var":
            d = self.declaration()
            if not self.at(":|"): return N("DeclStmt", l, Decl=d)
            v = d.Specs[-1]
            if not d.paren and len(v.Names) > 1: self.reject("expected one variable before :|")
            if d.paren or len(v.Names) != 1 or not v.Type or v.Values: self.refuse("expected one variable with a type before :|")
            self.next(); return F(":|", [v.Names[0], v.Type, self.expr()])
        if k == "ghost" and not self.peek(1, "struct", "["): self.next(); return F(k, body=[self.stmt()])
        if k in ("fold", "unfold", "assume", "refute", "inhale", "exhale", "apply"): self.next(); return F(k, [self.expr()])
        if k == "assert":
            self.next(); e = self.expr()
            if not self.got("by"): return F(k, [e])
            op = "assert by contra" if self.got("contra") else "assert by"; return F(op, [e], [self.block()])
        if k == "openDupPkgInv": self.next(); return F(k)
        if k == "package": self.next(); w = self.control(self.expr); return F(k, [w], [self.block()] if self.at("{") else [])
        if k == "critical": self.next(); self.bare = True; e = self.expr(); self.bare = False; return F(k, [e], self.round())
        if k == "proof":
            self.next(); fn = self.inside(lambda: self.binary(self.G.prec["implements"] + 1)); self.want("implements")
            u = self.use(self.twobraces()); return F(k, [fn], [self.block()], use=u)
        if k == "match":
            self.next(); on = self.control(self.expr); self.want("{"); cs = []
            while not self.at("}"): c = self.case(); c.body = self.stmts("case", "default", "}"); cs.append(c)
            self.want("}"); return F(k, [on], cases=cs)
        if k in ("go", "defer"):
            self.next()
            if k == "defer" and self.at("fold", "unfold"): return F(k, body=[self.stmt()])
            e = self.expr()
            if unparen(e).k != "CallExpr": return F(k, [e])
            return N("GoStmt" if k == "go" else "DeferStmt", l, Call=unparen(e))
        if k == "return": self.next(); return N("ReturnStmt", l, Results=[] if self.at(";", "}", ")") else self.exprs())
        if k in ("break", "continue", "goto", "fallthrough"):
            self.next(); s = N("BranchStmt", l, Tok=k)
            if k == "goto" or k != "fallthrough" and self.at("name"): s.Label = self.name().Name
            return s
        if k == "if": return self.ifs()
        if k in ("switch", "select"): return self.switches(k)
        if k == "for": return self.loop(N("Spec", l, clauses=[], measures=[], flags=[]))
        if k in ("outline", "invariant") or k in SPEC:
            s = self.spec()
            if self.at("for"):
                if any(c[0] != "invariant" for c in s.clauses) or len(s.measures) > 1 or s.flags: self.refuse("this specification does not belong to a loop")
                return self.loop(s)
            self.noinv(s); self.want("outline"); return F("outline", body=self.round(), spec=s)
        if k == "name" and self.peek(1, ":"):
            n = self.name(); self.want(":")
            return N("LabeledStmt", l, Label=n.Name, Stmt=N("EmptyStmt", l) if self.at(";", "}", ")", "case", "default") else self.stmt())
        return self.simple()
    def twobraces(self):
        d = 0
        for i in range(self.i, len(self.ts)):
            k = self.ts[i].kind
            if k == "{": d += 1
            elif k == "}":
                d -= 1
                if d == 0: return self.ts[i + 1].kind == "{"
            elif k == ";" and d == 0: return False
        return False
    def beforeblock(self):
        d = 0
        for t in self.ts[self.i:]:
            d += (t.kind in ("(", "[")) - (t.kind in (")", "]"))
            if t.kind == "{" and d == 0: return True
            if t.kind in (";", "") and d <= 0: return False
        return False
    def simple(self):
        l = self.line; left = self.exprs(); k = self.tok.kind
        if k in ASSIGN:
            if k == ":=" and any(e.k != "Ident" for e in left): self.refuse("expected names before :=")
            self.next(); s = N("AssignStmt", l, Lhs=left, Tok=k)
            if self.at("range") and (not self.peek(1, "(") or self.beforeblock()) and self.level < 0 and k in ("=", ":="): return s
            s.Rhs = self.exprs()
            if k not in ("=", ":=") and (len(left) != 1 or len(s.Rhs) != 1): self.refuse("an assignment with an operator has one variable")
            return s
        if len(left) != 1: self.refuse("expected an assignment")
        if k in ("++", "--"): self.next(); return N("IncDecStmt", l, X=left[0], Tok=k)
        if k == "<-": self.next(); return N("SendStmt", l, Chan=left[0], Value=self.expr())
        return N("ExprStmt", l, X=left[0])
    def cond(self, s):
        if s is not None and s.k != "ExprStmt": self.refuse("expected a condition")
        return s and s.X
    def ifs(self):
        s = N("IfStmt", self.want("if"))
        def head():
            first = None if self.at(";") else self.simple()
            if self.got(";"): s.Init, s.Cond = first, self.expr()
            else: s.Cond = self.cond(first)
        self.control(head); s.Body = self.block()
        if self.got("else"): s.Else = self.ifs() if self.at("if") else self.block()
        return s
    def switches(self, k):
        l = self.next().line; init = tag = None
        if k == "switch":
            def head():
                init, tag = None, None if self.at(";", "{") else self.simple()
                if self.got(";"): init, tag = tag, None if self.at("{") else self.simple()
                return init, tag
            init, tag = self.control(head)
        self.want("{"); old, self.level = self.level, 0; cs = []
        while not self.at("}"):
            c = N("CaseClause" if k == "switch" else "CommClause", self.line, List=[])
            if not self.got("default"):
                self.want("case")
                if k == "switch": c.List = self.exprs()
                else: c.Comm = self.simple()
            self.want(":"); c.Body = self.stmts("case", "default", "}"); cs.append(c)
        self.level = old; self.want("}")
        if k == "select": return N("SelectStmt", l, Cases=cs)
        v = tag and (tag.X if tag.k == "ExprStmt" else tag.Rhs[0] if tag.k == "AssignStmt" and tag.Tok == ":=" and len(tag.Lhs) == len(tag.Rhs) == 1 else None)
        if v and v.k == "TypeAssertExpr" and v.Type is None: return N("TypeSwitchStmt", l, Init=init, Assign=tag, X=v.X, Cases=cs)
        return N("SwitchStmt", l, Init=init, Tag=self.cond(tag), Cases=cs)
    def loop(self, spec):
        l = self.want("for"); s = N("ForStmt", l, spec=spec)
        def ranged(a):
            self.want("range"); s.k = "RangeStmt"
            if a is not None and len(a.Lhs) > 2 and not self.G.more: self.refuse("a range has at most two variables")
            s.Lhs, s.Tok = (a.Lhs, a.Tok) if a else ([], None)
            s.X = self.expr()
            if self.got("with") and self.at("name"): s.With = self.name()
        def head():
            if self.at("{"): return
            if self.at("range") and not self.peek(1, "("): return ranged(None)
            first = None
            if not self.at(";"):
                first = self.simple()
                if first.k == "AssignStmt" and first.Rhs is None: return ranged(first)
            if not self.got(";"): s.Cond = self.cond(first); return
            s.Init = first
            if not self.at(";"): s.Cond = self.expr()
            self.want(";")
            if not self.at("{"): s.Post = self.simple()
        self.control(head); s.Body = self.block(); return s


# ---------------------------------------------------------------- kinds and needs: raw_fe_walk.go, raw_fe_check.go, raw_fe_lower.go, raw_jump_exec.go

BOOL, INT, UNTYPED, PERM, ASSERT, NIL, STRING = ("bool",), ("int",), ("untypedint",), ("perm",), ("assertion",), ("nil",), ("string",)
SCALAR = {"int": "int", "untypedint": "int", "bool": "bool"}
COMPARE, ARITH = ("==", "!=", "<", "<=", ">", ">="), ("+", "-", "*", "/", "%")


class Registry:
    """What has a handler. A key is found as stem:kind, then as stem, as rule and feFind do."""
    def __init__(self, S):
        self.rows, self.hooks = registrations(S)
        self.typing = collections.defaultdict(set); self.lowering = collections.defaultdict(set)
        self.lane = {(what, field, key): lane for what, lane, field, key, at in self.rows}
        for what, lane, field, key, at in self.rows: getattr(self, what)[field].add(key)
        text = re.search(r"var feCore = .*?\{(.*?)\n\}\(\)", S.check, re.S)[1]
        self.core = set(re.findall(r'"([^"]+:[^"]+|name|sel|call)"', text.split("} {")[0]))
        if re.search(r"range feAssigns \{\s*m\[\"stmt:\"\+op\]", text): self.core |= {"stmt:" + op for op in ASSIGN}
        if len(self.core) < 30: raise SystemExit("feCore was not read")
        self.foreign = set(re.findall(r'"(\w+)": true', S.table("raw_fe_check.go", "feForeign")))
        self.builtin = set(re.findall(r'"(\w+)"', re.search(r"switch id\.Name \{\s*case ([^:]*):", S.registry)[1]))
        # Facts that the code below states by itself.
        for name, pattern in (
            ("raw_fe_registry.go", r'x\.Op == "old" && label != nil \{\s*return "form:old\[\]"'), ("raw_fe_load.go", r"p, err := flowLoad\(sources, options\)"), ("raw_flow_packages.go", r"f\.options = false"), ("raw_flow_packages.go", r"InFileIncludes\("),
            ("raw_fe_lower.go", r"feFind\(feLowerings\.Makes, l\.keys"), ("raw_fe_lower.go", r"func \(r \*jumpRun\) converted"), ("raw_fe_lower.go", r'stem = "un:&lit"'),
            ("raw_fe_lower.go", r'return \[\]string\{"un:&:mem"\}'), ("raw_fe_shared.go", r'return "mem:name"'), ("raw_fe_nil.go", r"feLowerings\.Zero\[l\.c\.kindOf\(t\)\]"),
            ("raw_flow_shared.go", r"func \(t flowShared\) makes"), ("raw_fe_call.go", r"func \(c \*feCheck\) inductive"), ("raw_fe_readonly.go", r"func \(c \*feCheck\) readOnly\("), ("raw_fe_parse.go", r"func \(p \*feParser\) reject"),
            ("raw_fe_lower.go", r'case "===", "!=="'), ("raw_fe_arith.go", r'out = append\(out, "assign:"\+k\)'), ("raw_fe_call.go", r"func \(l feLowered\) callStatement"),
            ("raw_fe_lower.go", r"l\.callStatement\("), ("raw_fe_lower.go", r"l\.pureCall\(")): S.cite(name, pattern)
        # A stem without a kind says less than its handler does: these are read from the handlers.
        self.go = set(re.findall(r'"(\w+)"', re.search(r"func tyGoKind\(.*?\n\}", S.of("raw_ty_expr.go"), re.S)[0]))
        self.gone = [g for g, (name, text) in REFUSALS.items() if not S.has(name, text)]
        self.extra = {"form": S.has("raw_fe_walk.go", "ok || x.Extra != nil && f == nil"), "stmt": S.has("raw_fe_control.go", "f == nil || x.Extra != nil")}
        self.cases = "CaseClause" in S.registry or "CaseClause" in S.check
        code = {n: "\n".join(re.sub(r"(^|\s)//.*", "", x) for x in t.splitlines()) for n, (l, t) in S.files.items()}  # a comment sets and calls nothing
        if "flowSharedFunctions(" not in code["raw_fe_load.go"]: raise SystemExit("raw_fe_load.go does not call flowSharedFunctions: read again how bodies are rewritten and correct File.rewrite")
        self.cells = bool(re.search(r"\babsLocations(\s+absCells)?\s*=[^=]", "".join(code.values())))
        joined = "".join(code.values())
        self.through = ("abstraction", "Through") in self.hooks["lowering"] or "feLowerings.Through =" in joined
        if self.through: self.gone.append("a call through an interface: feLowering.Through is registered by nobody")
        self.declares = ("heap", "Declares") in self.hooks["lowering"]
        if re.search(r"flowImportable\[[^\]]+\] =", joined): raise SystemExit("a lane sets flowImportable: read which kinds and correct File.imported")
        self.stubs = set(re.findall(r'"([^"]+)"', re.search(r"gobraStubs = \[\]string\{(.*?)\}", joined, re.S)[1]))
        self.covers = bool(re.search(r"\bc\.covers\(", "".join(t for n, t in code.items() if n != "raw_fe_load.go")))

    def missing(self, table, stem, kind, exact=False):
        """None if there is a handler, else the key that is wanted."""
        have = set().union(*(table[f] for f in (("Types", "Exprs", "Stmts") if table is self.typing else ("Values",))))
        if stem in have or f"{stem}:{kind}" in have: return None
        related = any(k.startswith(stem + ":") for k in have)
        if kind is None: return None if related else stem  # the kind was not inferred
        return f"{stem}:{kind}" if related or exact else stem


# What the sources refuse whatever is registered: the text by which each refusal is found.
# One whose text is gone is no longer counted, and the report names it.
REFUSALS = {
    "an option other than -I": ("raw_fe_check.go", '"an option comment"'), "an import of a stub or of Go files": ("raw_flow_imports.go", "gobraStubs = "),
    "an unqualified import in a package of several files": ("raw_flow_packages.go", "an unqualified import in a package of several files"),
    "a predicate, implementation, interface, ADT, domain or closure in an imported package": ("raw_flow_packages.go", '"%s in an imported package"'),
    "a type of one name in two packages": ("raw_flow_packages.go", '"a type %s in two packages"'),
    "a mayInit, opensInvariants, atomic or backend specification": ("raw_fe_check.go", "a mayInit, opensInvariants, atomic or backend specification"),
    "a global variable": ("raw_fe_check.go", "global variables are outside the shared checker"), "a ghost constant": ("raw_fe_check.go", "ghost constants are outside"),
    "several constants on one line": ("raw_fe_check.go", '"several constants on one line"'), "a function named init or _": ("raw_fe_check.go", 'x.Name.Name == "init"'),
    "several termination measures": ("raw_fe_check.go", '"several termination measures"'), "old[#lhs]": ("raw_fe_walk.go", '"old[#lhs]"'),
    "a call of a function value": ("raw_fe_walk.go", "a call of something other than a declared function"),
    "a termination measure with a condition": ("raw_fe_load.go", "a termination measure with a condition"), "a loop measure that is not one integer": ("raw_fe_load.go", "a loop measure that is not one integer"),
    "a loop without a measure in a function with one": ("raw_fe_load.go", "a loop without a measure in a function with one"),
    "a call that is not pure, inside an expression": ("raw_fe_lower.go", "a call that is not pure, inside an expression"),
    "a call of a pure function with recursion that is no simple induction": ("raw_fe_call.go", "a call of a pure function with this kind of recursion"),
    "a call of a pure function that reads memory and has no visible body": ("raw_fe_call.go", "a pure function that reads memory and has no visible body"),
    "a call that forwards results, has a variadic parameter or names a method by its type": ("raw_fe_call.go", "or has a variadic parameter"),
    "a call through an interface: feLowering.Through is registered by nobody": ("raw_fe_call.go", "feLowerings.Through == nil"),
    "a call of a pure interface method, or one with a measure": ("raw_abs_call.go", "a call of a pure method, or one with a measure, through an interface"),
    "a value for a place of another type": ("raw_fe_lower.go", '"a value of type %s for a place of type %s"'),
    "an allocation inside a specification or a pure function": ("raw_fe_lower.go", "an allocation inside an expression"),
    "a shared variable that is no local variable": ("raw_fe_shared.go", "%s is shared and not a local variable"),
    # what a registered handler refuses by the kind or the form of its operand
    "acc of a Go map, which is not a pointer": ("raw_heap_cells.go", '"acc of %s, which is not a pointer"'),
    "acc of a struct, array, interface or other value, which is not a pointer": ("raw_heap_cells.go", '"acc of %s, which is not a pointer"'), "a promoted field or element in memory": ("raw_heap_cells.go", '"%s is not a field of the struct itself"'),
    "make with a length that is not a constant": ("raw_heap_slice.go", "make of a length that is not a constant needs permission for every index"),
    "a comparison of pointers to a type of size zero": ("raw_heap_lower.go", "a comparison of pointers to a type of size zero"),
    "a quantifier over a struct, a slice or an array of structs": ("raw_th_quantifier.go", '"a quantifier over %s is not modelled"'),
    "a collection of structs, interfaces or other values without a solver sort": ("raw_coll_lower.go", "a collection type that has no solver sort: an array, or a struct with a field that has none"),
    "range of a dictionary": ("raw_coll_lower.go", "range of a dictionary: solver/logic has no value set of a map yet"), "domain of a Go map": ("raw_coll_lower.go", "domain of a Go map outside what is modelled"),
    "dict of a Go map": ("raw_coll_lower.go", "dict of a Go map outside what is modelled"), "unfolding whose value is no integer or condition": ("raw_abs_fold.go", "unfolding gives an integer or a condition only"),
    "a predicate amount that is not a constant fraction": ("raw_abs_fold.go", "only constant permission amounts are supported with predicates"),
    "several accesses in one assume": ("raw_abs_state.go", "several accesses in one assume"),
    "an interface that holds something other than an integer, a condition or a pointer": ("raw_abs_value.go", '"a value of type %s in an interface"'),
    "a type assertion to an interface": ("raw_abs_value.go", "a type assertion to an interface with methods or a name"),
    "an interface method with a termination measure": ("raw_abs_call.go", "an interface method with a termination measure of its own"),
    "an implementation proof with a body": ("raw_abs_call.go", '"an implementation proof with a body"'),
    "a proof for an interface method that is pure or must terminate": ("raw_abs_proof.go", "an implementation proof for a pure or an atomic method, or one with special clauses"),
    "a call of a built-in member of a channel, such as Init": ("raw_abs_channel.go", 'case "Init":'),
    "new in ghost code": ("raw_ty_expr.go", '"new in ghost code, which gives a ghost pointer"'), "* of a ghost pointer": ("raw_ty_expr.go", '"a ghost pointer"'),
    "& of a ghost place": ("raw_ty_expr.go", '"& of a ghost location, which gives a ghost pointer"'), "a whole array in memory that is copied to memory": ("raw_heap_lower.go", "a whole array in memory that is copied to memory"),
    "a type error that native keeps and upstream does not have (parity-packages/divergences)": ("raw_package_check.go", "no new variables on left side of :="),
    "an ADT field without a name": ("raw_th_adt.go", "an embedded field of an ADT"),
    "a go statement with something other than a declared function or method": ("raw_abs_go.go", "a go statement with something other than a declared function or method"),
    "len of a type that is not Go's": ("raw_ty_expr.go", '"len of a %s"'), "cap of a type that is not Go's": ("raw_ty_expr.go", '"cap of a %s"'),
    "memory that holds a value of this kind": ("raw_heap_cells.go", '"a cell of type %s is not in this slice"'),
    "a call or an allocation that only runs if the left operand of && or || asks for it": ("raw_flow_rewrite.go", "a call or an allocation that only runs if the left operand of && or || asks for it"),
    "a call or an allocation inside an index, a field or a form": ("raw_flow_rewrite.go", '"a call or an allocation inside a %T"'), "a call or an allocation in what is assigned to": ("raw_flow_rewrite.go", "a call or an allocation in what is assigned to"),
    "a call or an allocation in the condition of a loop": ("raw_flow_rewrite.go", "a call or an allocation in the condition of a loop"), "a call or an allocation in a case of a switch": ("raw_flow_rewrite.go", "a call or an allocation in a case, where"),
    "a call or an allocation after an initializer": ("raw_flow_rewrite.go", "a call or an allocation in a condition after an initializer"), "a break or fallthrough of a switch": ("raw_flow_rewrite.go", "a break that leaves a switch in Go"),
    "several assignments, one to something that is not a variable": ("raw_flow_rewrite.go", "several assignments, one to something that is not a variable"),
    "several variables with one value that is no call, map element, receive or type assertion": ("raw_flow_rewrite.go", "several variables with one value that is not"),
    "a return that reads a result it assigns first": ("raw_flow_rewrite.go", "a return that reads a result it assigns first"),
    "a call of a closure in code: the rewriting knows functions and methods only": ("raw_flow_rewrite.go", "a call of something that is not one function"),
    "a defer in a loop": ("raw_flow_defer.go", "defer in a loop"), "a defer of a method whose receiver is not a pointer": ("raw_flow_defer.go", "defer of a method whose receiver is not a pointer"),
    "a defer of something that is not a call that runs": ("raw_flow_defer.go", "defer of something that is not a call that runs"), "a range over a map": ("raw_flow_range.go", '"a range over a map"'),
    "a go statement in a loop": ("raw_fe_lower.go", "*ast.GoStmt"),
    "a termination measure of an outline that is not bare": ("raw_flow_outline.go", "a termination measure of an outline that is not a bare decreases"),
    "a product, quotient or remainder of two unknowns": ("raw_fe_lower.go", "token.ADD, token.SUB, token.MUL, token.QUO, token.REM"),
}


class File:
    """One upstream file: the keys it needs (T typing, L lowering) and what refuses it without a key (GT, GL)."""
    def __init__(self, R, tree, shared, links=(), dots=(), order=()):
        """links has the package of each qualifier, dots those imported without one, order all that it uses."""
        self.R, self.f, self.far, self.dots, self.coding = R, tree, list(order), list(dots), False; self.ghosting = False
        self.T, self.L, self.GT, self.GL, self.used, self.calls, self.inside, self.todo, self.bodies, self.lines, self.memory = {}, {}, {}, {}, set(), {}, None, [], [], [], bool(shared)
        self.pkg, self.methods, self.env, self.unsure = {q: ["import", u] for q, u in links}, {k: v for u in self.far for k, v in u.methods.items()}, [{}], 0
        for u in self.far: self.calls.update(u.calls)
        self.collect()
        for d in tree.Decls: self.decl(d)
        for d, env in self.bodies:
            self.env = env; [self.store("Fresh", self.tval(f.Type), f) for f in (d.Recv or []) + (d.Args or [])]; self.walked(d.Body)
        for d, env in self.todo: self.env = env; self.lowered(d)
        if shared and not R.declares: self.L["member @"] = shared[0].line

    # ---- typing
    def need(self, stem, kind, n, exact=False):
        self.used |= {stem, f"{stem}:{kind}"}; self.note("typing", ("Types", "Exprs", "Stmts"), [f"{stem}:{kind}", stem], n)
        k = self.R.missing(self.R.typing, stem, kind, exact)
        if k and k not in self.R.core and stem not in self.R.core: self.T.setdefault(k, n.line)
        elif kind is None: self.unsure += 1
    def note(self, what, fields, ks, n):
        """Remember the lane whose handler takes the node, and the line."""
        for k in ks:
            lane = next((self.R.lane[what, f, k] for f in fields if (what, f, k) in self.R.lane), None)
            if lane: return self.lines.append((lane, n.line))
    def gate(self, n, what): what in self.R.gone or self.GT.setdefault(what, n.line)
    def look(self, name):
        for s in reversed(self.env):
            if name in s: return s[name]
        if name in self.pkg: return self.pkg[name]
        return next((u.pkg[name] for u in self.dots if name in u.pkg), None)
    def home(self, name):
        """The package that declares the type name: no two do."""
        return next((u for u in [self] + self.far if u.pkg.get(name, [0])[0] == "type"), None)
    def qualified(self, e):
        """What q.name stands for if q is an import, else None."""
        q = e.k == "SelectorExpr" and e.X.k == "Ident" and self.look(e.X.Name)
        return (q[1], q[1].pkg.get(e.Sel.Name) or [None]) if q and q[0] == "import" else None
    def under(self, t):
        for _ in range(20):
            if t and t[0] == "single": t = t[1]
            elif t and t[0] == "named": t = self.underlying(t[1])
            else: break
        return t
    def underlying(self, name):
        u = self.home(name)
        if u is None: return None
        if u is not self: return u.underlying(name)
        n = self.pkg[name]
        if n[2] is None: n[2] = self.tval(n[1].Type)
        return n[2]
    def kind(self, t):
        t = self.under(t)
        if not t: return None
        return {"float": "untypedfloat"}.get(t[0], t[0])

    def collect(self):
        for d in self.f.Decls:
            if d.k == "GenDecl" and d.Tok == "import":
                continue
            elif d.k == "GenDecl":
                for s in d.Specs:
                    if d.Tok == "type": self.pkg[s.Name.Name] = ["type", s, None]
                    elif d.Tok == "const":
                        for x in s.Names: self.pkg[x.Name] = ["const", s]
                        if s.ghost: self.gate(s, "a ghost constant")
                        if len(s.Names) > 1 and s.Values: self.gate(s, "several constants on one line")
                    else:
                        self.gate(s, "a global variable")
                        for x in s.Names: self.pkg[x.Name] = ["var", s]
            elif d.k == "FuncDecl":
                if d.Recv:
                    t = unparen(d.Recv[0].Type); t = unparen(t.X) if t.k == "StarExpr" else t
                    self.methods[t.Name, d.Name.Name] = d
                else: self.pkg[d.Name.Name] = ["func", d]
                if d.Name.Name in ("_", "init"): self.gate(d, "a function named init or _")
            elif d.k == "Member" and d.Op == "pred":
                if d.Recv:
                    t = unparen(d.Recv[0].Type); t = unparen(t.X) if t.k == "StarExpr" else t
                    self.methods[t.Name, d.Name.Name] = d
                else: self.pkg[d.Name.Name] = ["pred", d]
        for name, n in list(self.pkg.items()):
            if n[0] != "type": continue
            t = n[1].Type
            for c in t.domain or []:
                if c.Name: self.pkg.setdefault(c.Name.Name, ["func", N("FuncDecl", c.line, Name=c.Name, Type=c.Type)])
            for c in t.adt or []: self.pkg.setdefault(c.Name.Name, ["con", name, c])

    def ghostly(self, x):
        """feSeparation.location: a place in ghost memory, by its variable, a field or a pointer on the way."""
        if x.k == "Ident": n = self.look(x.Name); return bool(n and len(n) > 3 and n[3])
        if x.k == "StarExpr": return self.kind(unparen(x.X).t) == "gpointer"
        if x.k == "SelectorExpr":
            t = unparen(x.X).t; u = self.under(t)
            if u and u[0] == "gpointer": return True
            u = self.under(u[1]) if u and u[0] == "pointer" else u
            if u and u[0] == "struct" and any(f.ghost and any(y.Name == x.Sel.Name for y in f.Names) for f in u[1].Fields): return True
            return self.kind(t) == "struct" and self.ghostly(unparen(x.X))
        if x.k == "IndexExpr": return self.kind(unparen(x.X).t) in ("gpointer", "ghostslice") or self.kind(unparen(x.X).t) == "array" and self.ghostly(unparen(x.X))
        return False
    def istype(self, e):
        e = unparen(e)
        if e.k == "Ident": n = self.look(e.Name); return n[0] == "type" if n else e.Name in BASIC
        if e.k == "StarExpr": return self.istype(e.X)
        if e.k == "SelectorExpr" and self.qualified(e): return self.qualified(e)[1][0] == "type"
        if e.k == "SelectorExpr": n = e.X.k == "Ident" and self.look(e.X.Name); return bool(n and n[0] == "type" and self.under(("named", e.X.Name)) and self.under(("named", e.X.Name))[0] == "adt")
        if e.k == "Form": return e.Op in ("seq", "set", "mset", "dict", "option", "gpointer", "ghost struct", "ghost slice", "pred", "adt", "domain")
        return e.k in ("ArrayType", "MapType", "ChanType", "FuncType", "StructType", "InterfaceType")

    def tval(self, e):
        """The type that a type expression denotes, without needs."""
        e = unparen(e)
        if e.k == "Ident":
            if e.Name == "integer": return UNTYPED
            if e.Name in BASIC: return (e.Name,)
            n, u = self.look(e.Name), self.home(e.Name)
            if n and n[0] == "type" or not n and u: return u.tval(u.pkg[e.Name][1].Type) if u.pkg[e.Name][1].alias else ("named", e.Name)
            return ("interface", None) if e.Name in ("any", "error") else None
        if e.k == "SelectorExpr" and self.qualified(e): return self.tval(e.Sel) if self.istype(e) else None
        if e.k == "SelectorExpr": return self.tval(e.X) if self.istype(e) else None
        if e.k == "StarExpr": return ("pointer", self.tval(e.X))
        if e.k == "ArrayType": return ("array" if e.Len else "slice", self.tval(e.Elt))
        if e.k == "Ellipsis": return ("variadic", self.tval(e.Elt))
        if e.k == "MapType": return ("gomap", self.tval(e.Value), self.tval(e.Key))
        if e.k == "ChanType": return ("chan", self.tval(e.Value))
        if e.k == "FuncType": return ("func", e)
        if e.k == "StructType": return ("struct", e)
        if e.k == "InterfaceType": return ("interface", e)
        if e.Op == "ghost struct": return ("struct", e.Args[0])
        if e.Op == "ghost slice": return ("ghostslice", self.tval(e.Args[0]))
        if e.Op == "dict": return ("dict", self.tval(e.Args[1]), self.tval(e.Args[0]))
        if e.Op in ("seq", "set", "mset", "option", "gpointer"): return (e.Op, self.tval(e.Args[0]))
        return (e.Op, e)

    def typ(self, e):
        e = unparen(e); key = None
        if e.k == "Ident":
            if e.Name in self.R.foreign and not self.look(e.Name): self.gate(e, f"the predeclared type {e.Name}")
        elif e.k == "SelectorExpr": self.qualified(e) or self.typ(e.X)
        elif e.k == "StarExpr": key = "pointer"; self.typ(e.X)
        elif e.k == "ArrayType":
            key = "array" if e.Len else "slice"
            if e.Len and not e.Len.open: self.expr(e.Len)
            self.typ(e.Elt)
        elif e.k == "Ellipsis": key = "variadic"; self.typ(e.Elt)
        elif e.k == "MapType": key = "map"; self.typ(e.Key); self.typ(e.Value)
        elif e.k == "ChanType": key = "chan"; self.typ(e.Value)
        elif e.k == "FuncType": key = "func"; self.fields(e.Params + e.Results)
        elif e.k == "StructType": key = "struct"; self.fields(e.Fields)
        elif e.k == "InterfaceType":
            key = "interface"
            if "interface" not in self.R.lowering["Members"]: self.L.setdefault("member interface", e.line)
            for f in e.Methods:
                t = f.Type
                if t.Op == "predicate": self.need("type:predicate", "", t); t = t.Type
                if t.k != "FuncType": self.typ(t); continue
                self.fields(t.Params + t.Results)
                if f.spec and any(m.tuple or m.cond for m in f.spec.measures): self.hold(f, "an interface method with a termination measure")
                if f.spec: self.env.append({}); self.bind(t.Params + t.Results); self.spec(f.spec, e); self.env.pop()
        elif e.k == "Form":
            key = e.Op
            for a in e.Args: self.typ(a)
            for c in e.adt or []:
                self.fields(c.Fields)
                if any(not f.Names for f in c.Fields): self.gate(e, "an ADT field without a name")
            for c in e.domain or []:
                if c.axiom: self.expr(c.axiom)
                else: self.fields(c.Type.Params + c.Type.Results)
        if key: self.need("type:" + key, "", e)
        if key in ("pointer", "slice", "map", "chan", "gpointer", "ghost slice"): self.memory = True
        return self.tval(e)
    def fields(self, fs):
        for f in fs: self.typ(f.Type)
    def bind(self, fs):
        for f in fs:
            for x in f.Names:
                self.env[-1][x.Name] = ["param", self.tval(f.Type)]
                if x.shared: self.hold(x, "a shared variable that is no local variable")

    def result(self, d):
        ts = [self.tval(f.Type) for f in d.Type.Results for _ in (f.Names or [0])]
        return ts[0] if len(ts) == 1 else ("tuple", ts)
    def constant(self, s):
        s = s.like or s
        if s.Type: return self.tval(s.Type)
        if not s.Values or s.open: return UNTYPED
        s.open = True  # one defined in terms of itself
        e = unparen(s.Values[0]); had = self.T, self.GT, self.unsure, self.used
        self.T, self.GT, self.used = {}, {}, set(); t = self.expr(e); self.T, self.GT, self.unsure, self.used = had
        s.open = False
        return t or UNTYPED

    def expr(self, e):
        e = unparen(e); e.t = self.operand(e); return e.t
    def operand(self, e):
        k, ex = e.k, self.expr
        if k not in ("CallExpr", "Ident") and self.istype(e): self.typ(e); return None
        if k == "Ident":
            if e.Name in ("true", "false"): return BOOL
            if e.Name == "nil": return NIL
            if e.Name in ("iota", "_"): return UNTYPED if e.Name == "iota" else None
            n = self.look(e.Name)
            if n is None:
                if e.Name in self.R.foreign: self.gate(e, f"the predeclared name {e.Name}")
                return None
            if n[0] == "const": return self.constant(n[1])
            if n[0] in ("param", "local"):
                e.mem = len(n) > 2 and n[2]; return n[1]
            if n[0] == "func": return ("func", n[1].Type)
            if n[0] == "pred": return ("pred", n[1])
            if n[0] == "var": return self.tval(n[1].Type) if n[1].Type else None
            return None
        if k == "BasicLit":
            self.need("literal", "", e)
            return {"int": UNTYPED, "rune": ("rune",), "string": STRING}.get(e.Kind, ("float",))
        if k == "BinaryExpr":
            l, r = ex(e.X), ex(e.Y); self.need("bin:" + e.Op, self.kind(r) if l == NIL or e.Op in ("==", "!=") and self.kind(r) == "interface" else self.kind(l), e)
            if e.Op in COMPARE: return BOOL
            if e.Op in ("&&", "||"): return ASSERT if ASSERT in (l, r) else BOOL
            if e.Op in ("<<", ">>"): return l
            return r if l == UNTYPED and r else l
        if k == "UnaryExpr":
            t = ex(e.X); self.need("un:" + e.Op, self.kind(t), e)
            if e.Op == "&" and self.ghostly(unparen(e.X)): self.gate(e, "& of a ghost place")
            if e.Op == "&": return ("gpointer" if self.ghostly(unparen(e.X)) else "pointer", t)
            if e.Op == "<-": u = self.under(t); return u[1] if u and u[0] == "chan" else None
            return BOOL if e.Op == "!" else t
        if k == "StarExpr":
            t = ex(e.X); self.need("un:*", self.kind(t), e)
            if self.kind(t) == "gpointer": self.gate(e, "* of a ghost pointer")
            u = self.under(t); return u[1] if u and u[0] in ("pointer", "gpointer") else None
        if k == "SelectorExpr": return self.select(e)
        if k == "IndexExpr":
            t = ex(e.X); ex(e.Index); self.need("index", self.kind(t), e); u = self.under(t)
            if u and u[0] in ("pointer", "gpointer"): u = self.under(u[1])
            if u and u[0] in ("mset",): return UNTYPED
            return u[1] if u and len(u) > 1 and u[0] != "struct" else ("byte",) if u == STRING else None
        if k == "SliceExpr":
            t = ex(e.X); [ex(i) for i in (e.Low, e.High, e.Max) if i]; self.need("slice", self.kind(t), e); u = self.under(t)
            return ("slice", u[1]) if u and u[0] in ("array", "variadic") else t
        if k == "TypeAssertExpr": ex(e.X); self.need("assert type", "", e); return self.typ(e.Type) if e.Type else None
        if k == "CallExpr": return self.call(e)
        if k == "CompositeLit": return self.literal(e)
        if k == "KeyValueExpr": ex(e.Key); return ex(e.Value)
        return self.form(e)

    def member(self, t, name, depth=0):
        """("field", type), ("method", decl), ("pred", decl) or None, also through embedding."""
        if not t or depth > 5: return None
        if t[0] in ("pointer", "gpointer"): t = t[1]
        if t and t[0] == "named" and (t[1], name) in self.methods: d = self.methods[t[1], name]; return "pred" if d.k == "Member" else "method", d
        u = self.under(t)
        if t and t[0] == "chan" and name in CHANNEL:
            pred, field = N("Form", 0, Op="pred", Args=[]), lambda t: N("Field", 0, Names=[], Type=t)
            params, result = CHANNEL[name]
            if result == "pred": return "pred", N("Member", 0, Op="pred", Args=[], channel=True)
            out = [field(N("Ident", 0, Name="int") if result == "int" else pred)] if result else []
            return "method", N("FuncDecl", 0, interface=True, channel=True, Type=N("FuncType", 0, Params=[field(pred)] * params, Results=out), spec=N("Spec", 0, clauses=[], measures=[], flags=["pure"] if result else []))
        if u and u[0] == "struct":
            for f in u[1].Fields:
                if any(x.Name == name for x in f.Names): return "field", self.tval(f.Type)
            for f in u[1].Fields:
                b = unparen(f.Type); b = b.X if b.k == "StarExpr" else b
                if not f.Names and name == (b.Sel or b).Name: return "field", self.tval(f.Type)
                if not f.Names and (m := self.member(self.tval(f.Type), name, depth + 1)): return m
        if u and u[0] == "interface" and u[1]:
            for f in u[1].Methods:
                if any(x.Name == name for x in f.Names): return ("pred", f) if f.Type.Op == "predicate" else ("method", N("FuncDecl", f.line, Type=f.Type, spec=f.spec, interface=True))
                if not f.Names and (m := self.member(self.tval(f.Type), name, depth + 1)): return m
        return None
    def select(self, e):
        self.used.add("sel")
        if self.istype(e.X):
            if ("abstraction", "Select") not in self.R.hooks["typing"]: self.gate(e, "a member of a type")
            m = self.member(self.tval(e.X), e.Sel.Name); e.m = m
            return ("func", m[1].Type) if m and m[0] == "method" else ("pred", m[1]) if m else None
        if q := self.qualified(e):
            u, n = q; e.far = n[0]
            if n[0] == "func": e.m = ("method", n[1]); return ("func", n[1].Type)
            return u.constant(n[1]) if n[0] == "const" else None
        t = self.expr(e.X); k = self.kind(t); m = e.m = self.member(t, e.Sel.Name)
        if k == "domain" or k == "adt" and ("solver", "Select") not in self.R.hooks["typing"]: self.T.setdefault(f"sel:{k}", e.line)
        if k in ("adt", "domain"):
            c = self.adtfield(t, e.Sel.Name); return c
        if not m: return None
        return m[1] if m[0] == "field" else ("func", m[1].Type) if m[0] == "method" else ("pred", m[1])
    def adtfield(self, t, name):
        u = self.under(t)
        if name.startswith("is"): return BOOL
        for c in (u[1].adt or []) if u and u[0] == "adt" else []:
            for f in c.Fields:
                if any(x.Name == name for x in f.Names): return self.tval(f.Type)
        return None

    def call(self, e):
        f = unparen(e.Fun)
        if f.k == "Ident" and f.Name in self.R.builtin and not self.look(f.Name):
            types = f.Name in ("new", "make")
            ts = [self.typ(a) if i == 0 and types else self.expr(a) for i, a in enumerate(e.Args)]
            e.stem = "call:" + f.Name; k = self.kind(ts[0]) if ts else ""; self.need(e.stem, k, e)
            if f.Name == "new" and self.ghosting: self.gate(e, "new in ghost code")
            if f.Name in ("len", "cap") and k and k not in self.R.go and f"{e.stem}:{k}" not in self.R.typing["Exprs"]: self.gate(e, f"{f.Name} of a type that is not Go's")
            return UNTYPED if f.Name in ("len", "cap") else ("gpointer" if self.ghosting else "pointer", ts[0]) if f.Name == "new" else ts[0] if f.Name == "make" and ts else ("tuple", [])
        if self.istype(f):
            t = self.typ(f); [self.expr(a) for a in e.Args]; e.stem = "call:conversion"; self.need(e.stem, self.kind(t), e); return t
        t = self.expr(f); [self.expr(a) for a in e.Args]
        if t and t[0] == "pred": e.stem = "call:pred"; self.need(e.stem, "", e); return ASSERT
        e.stem = "call"; self.used.add("call"); m = f.m if f.k == "SelectorExpr" else None; n = self.look(f.Name) if f.k == "Ident" else None
        if n and n[0] == "func" or m and m[0] == "method":
            d = n[1] if n else m[1]; e.callee = d; self.calls.setdefault(id(self.inside), []).append(d); return self.result(d)
        if n and n[0] in ("param", "local") or m or f.k not in ("Ident", "SelectorExpr"): self.gate(e, "a call of a function value")
        u = self.under(t); return self.result(N("X", 0, Type=u[1])) if u and u[0] == "func" else None

    def literal(self, e, at=None):
        if e.Type is None: t = at
        else:
            base = unparen(e.Type); n = self.look(base.Name) if base.k == "Ident" else None
            m = self.member(self.expr(base.X), base.Sel.Name) if base.k == "SelectorExpr" and not self.istype(base) and not self.istype(base.X) else None
            if base.Name == "PredTrue" and n is None or n and n[0] == "pred" or m and m[0] == "pred":
                self.used.add("lit"); e.stem = "lit:pred"
                if ("abstraction", "Literal") not in self.R.hooks["typing"]: self.T.setdefault("lit:pred", e.line)
                [self.expr(x) for x in e.Elts if unparen(x).Name != "_"]; return ("pred", None)
            if n and n[0] == "con": t = ("named", n[1]); ("solver", "Literal") in self.R.hooks["typing"] or self.need("lit", "adt", e, True)
            else: t = self.typ(e.Type)
        u = self.under(t); e.t = t
        def value(x, want):
            if x.k == "CompositeLit" and x.Type is None: x.t = self.literal(x, want)
            else: self.expr(x)
        if u and u[0] == "adt": u = ("struct", next((c for c in u[1].adt or [] if e.Type is not None and c.Name.Name in (unparen(e.Type).Name, (unparen(e.Type).Sel or c.Name).Name)), N("AdtClause", 0, Fields=[])))
        for i, x in enumerate(e.Elts):
            kv = x.k == "KeyValueExpr"; want = u[1] if u and len(u) > 1 and u[0] not in ("struct", "adt") else None
            if u and u[0] in ("struct", "adt"):
                name = x.Key.Name if kv else None; names = [(y.Name, f.Type) for f in (u[1].Fields or []) for y in (f.Names or [N("Ident", 0, Name="")])]
                want = next((self.tval(ty) for y, ty in names if y == name), None) if kv else self.tval(names[i][1]) if i < len(names) else None
            elif kv: value(x.Key, u[2] if u and len(u) > 2 else None)
            value(x.Value if kv else x, want)
        if not e.stem and self.kind(t) != "adt": self.need("lit", self.kind(t), e)
        return t

    def form(self, e):
        op, stem = e.Op, "bin:" + e.Op if e.Op in self.R.binary and len(e.Args) == 2 else "form:" + e.Op + ("[]" if e.label else "")
        e.stem = stem; self.env.append({}); t0 = None
        for v in e.Vars or []: t = self.typ(v.Type); [self.env[-1].__setitem__(x.Name, ["param", t]) for x in v.Names]
        for x in e.triggers or []: self.expr(x)
        if e.closure: self.function(e.closure, True)
        if e.use: self.use(e.use)
        if e.Type: self.typ(e.Type)
        ts = []
        for i, a in enumerate(e.Args):
            if op == "acc" and i == 1 and unparen(a).Name == "_": ts.append(PERM); continue
            if op == "?name": continue
            ts.append(self.expr(a))
            if op == "let" and i < len(e.names) and len(e.names) == len(e.Args) - 1: self.env[-1][e.names[i].Name] = ["local", ts[-1]]
        t0 = ts[0] if ts else None; vals = []
        for c in e.cases or []:
            self.env.append({}); c.pattern and self.pattern(c.pattern); vals.append(self.expr(c.value)); self.env.pop()
        self.env.pop()
        if stem not in self.R.core: self.need(stem, self.kind(t0) if ts else "", e)
        else: self.used.add(stem)
        if self.R.extra["form"] and op in ("match", "func", "as", "implements") and not self.T.keys() & {stem}: self.gate(e, f"{stem} is registered, but raw_fe_walk.go refuses it before its handler runs (Extra)")
        if op == "old" and e.label == "#lhs": self.gate(e, "old[#lhs]")
        if op in ("forall", "exists", "let", "unfolding", "asserting", "==>"): return ts[-1]
        if op == "?:": return ts[2] if ts[1] in (UNTYPED, NIL, None) else ts[1]
        if op in ("old", "before", "reveal", "to seq"): return t0 if op != "to seq" else ("seq", (self.under(t0) or (0, None))[1])
        if op in ("writePerm", "noPerm"): return PERM
        if op in ("acc", "--*"): return ASSERT
        if op == "as": return t0
        if op == "func": return ("func", e.closure.Type)
        if op in ("some", "none"): return ("option", t0 if op == "some" else self.tval(e.Type))
        if op == "get": u = self.under(t0); return u[1] if u and u[0] == "option" else None
        if op == "update": return t0
        if op.endswith(" range"): return (op.split()[0], UNTYPED)
        if op.startswith("to "): u = self.under(t0); return (op[3:], u[1] if u and len(u) > 1 else None)
        if op in ("domain of", "range of"): u = self.under(t0); return ("set", u[2 if op[0] == "d" else 1] if u and len(u) > 2 else None)
        if op in ("union", "intersection", "setminus", "++"): return t0
        if op == "#": return UNTYPED
        if op == "match": return next((v for v in vals if v not in (None, UNTYPED, NIL)), vals[0] if vals else None)
        return BOOL if op not in ("typeOf", "type") else ("type",)
    def pattern(self, p):
        p = unparen(p)
        if p.Op == "?name": self.need("form:?name", "", p); self.env[-1][p.Args[0].Name] = ["local", None]
        elif p.k == "CompositeLit": [self.pattern(x.Value if x.k == "KeyValueExpr" else x) for x in p.Elts]
        elif p.Name != "_": self.expr(p)
    def use(self, u):
        for x in u.params: self.expr(x.Value if x.k == "KeyValueExpr" else x)

    def spec(self, s, n):
        old, self.ghosting = self.ghosting, True; self._spec(s, n); self.ghosting = old
    def _spec(self, s, n):
        if set(s.flags) & {"mayInit", "opensInvariants", "atomic", "#backend"}: self.gate(n, "a mayInit, opensInvariants, atomic or backend specification")
        for _, _, e in s.clauses: self.expr(e)
        for m in s.measures: [self.expr(e) for e in m.tuple + ([m.cond] if m.cond else [])]
        if len(s.measures) > 1: self.gate(n, "several termination measures")

    def decl(self, d):
        if d.k == "GenDecl":
            for s in d.Specs:
                if d.Tok == "type": self.typ(s.Type); continue
                if s.Type: self.typ(s.Type)
                [self.expr(e) for e in s.Values]
        elif d.k == "FuncDecl": self.function(d)
        else:
            if d.Op not in self.R.typing["Members"]: self.T.setdefault("member:" + d.Op, d.line)
            if d.Op not in self.R.lowering["Members"]: self.L.setdefault("member " + d.Op, d.line)
            elif d.Op == "pred" and d.Body and not self.R.covers: self.GL.setdefault("a predicate or proof that no lane says it has checked (covers)", d.line)
            [self.typ(t) for t in d.Types or [] if t.k != "BasicLit"]
            if d.Op == "implements":
                if d.Methods or d.Aliases: self.hold(d, "an implementation proof with a body")
                self.proving(self.tval(d.Types[1]), d)
            self.env.append({}); fs = (d.Recv or []) + (d.Args or []); self.fields(fs); self.bind(fs)
            if d.Body:
                self.expr(d.Body)
                if d.Op == "pred": self.bodies.append((d, [dict(x) for x in self.env]))
            for _, v in d.Aliases or []: self.expr(v)
            for m in d.Methods or []: self.function(m, True)
            self.env.pop()

    def function(self, d, inner=False):
        if not inner: self.inside = d; self.ghosting = bool(d.ghost)
        self.env.append({}); fs = (d.Recv or []) + d.Type.Params + d.Type.Results
        self.fields(fs); self.bind(fs)
        if d.Name is not None and inner: self.env[-1][d.Name.Name] = ["func", d]
        self.spec(d.spec, d)
        if "trusted" in d.spec.flags: d.Body = None
        if d.Body and d.Body.share: self.hold(d, "a shared variable that is no local variable")
        if d.Body: self.block(d.Body.List)
        env = [dict(x) for x in self.env]; self.env.pop()
        if not inner: self.todo.append((d, env))  # when every function has its types

    # ---- statements, typing
    def block(self, ss):
        self.env.append({}); [self.stmt(s) for s in ss]; self.env.pop()
    def define(self, names, values, t=None):
        ts = [v.t for v in map(unparen, values)]
        if len(ts) == 1 and len(names) > 1:
            u = ts[0]; ts = list(u[1]) if u and u[0] == "tuple" else [u, BOOL]
        for i, x in enumerate(names):
            x.mem, x.t = bool(x.shared), t or (INT if i < len(ts) and ts[i] == UNTYPED else ts[i] if i < len(ts) else None)
            self.env[-1][x.Name] = ["local", x.t, x.mem, self.ghosting]
    def key(self, s):
        return {"FStmt": lambda: s.Op, "AssignStmt": lambda: s.Tok, "IncDecStmt": lambda: s.Tok, "BranchStmt": lambda: s.Tok}.get(s.k, lambda: STMT[s.k])()
    def stmt(self, s):
        k = s.k; key = "stmt:" + self.key(s); self.used.add(key)
        if key not in self.R.core: self.need(key, "", s)
        if k in ("SwitchStmt", "TypeSwitchStmt", "SelectStmt") and key not in self.T and not self.R.cases: self.gate(s, "feAdmit refuses a case clause: feStmtKey has no key for it")
        if k == "BlockStmt": self.block(s.List)
        elif k == "LabeledStmt": self.stmt(s.Stmt)
        elif k == "DeclStmt":
            if s.Decl.Tok != "var": self.gate(s, "a local type or constant")
            for v in s.Decl.Specs:
                if v.Type: self.typ(v.Type)
                if v.Values: [self.expr(e) for e in v.Values]
                if v.Names: self.define(v.Names, v.Values, self.tval(v.Type) if v.Type else None)
        elif k == "AssignStmt":
            [self.expr(e) for e in s.Rhs]
            if s.Tok == ":=": self.define(s.Lhs, s.Rhs)
            else: [self.expr(e) for e in s.Lhs if unparen(e).Name != "_"]
        elif k in ("IncDecStmt", "ExprStmt"): self.expr(s.X)
        elif k == "SendStmt": self.expr(s.Chan); self.expr(s.Value)
        elif k in ("GoStmt", "DeferStmt"): self.expr(s.Call)
        elif k == "ReturnStmt": [self.expr(e) for e in s.Results]
        elif k == "IfStmt":
            self.env.append({}); s.Init and self.stmt(s.Init); self.expr(s.Cond); self.stmt(s.Body); s.Else and self.stmt(s.Else); self.env.pop()
        elif k == "ForStmt":
            self.env.append({}); s.Init and self.stmt(s.Init); s.Cond and self.expr(s.Cond); self.spec(s.spec, s); s.Post and self.stmt(s.Post); self.stmt(s.Body); self.env.pop()
        elif k == "RangeStmt":
            self.env.append({}); u = self.under(self.expr(s.X))
            if u and u[0] == "gomap": self.gate(s, "a range over a map")
            ts = [INT, u[1]] if u and u[0] in ("slice", "array", "variadic") else [u[2], u[1]] if u and len(u) > 2 else [None, None]
            if s.Tok == ":=":
                for x, t in zip(s.Lhs, ts): self.env[-1][x.Name] = ["local", t]
            else: [self.expr(x) for x in s.Lhs if unparen(x).Name != "_"]
            if s.With: self.env[-1][s.With.Name] = ["local", INT]
            self.spec(s.spec, s); self.stmt(s.Body); self.env.pop()
        elif k in ("SwitchStmt", "TypeSwitchStmt", "SelectStmt"):
            self.env.append({}); s.Init and self.stmt(s.Init); s.Tag and self.expr(s.Tag); x = s.X and self.expr(s.X)
            for c in s.Cases:
                self.env.append({}); ts = []
                for e in c.List: ts.append(self.typ(e)) if k == "TypeSwitchStmt" and unparen(e).Name != "nil" else self.expr(e)
                if k == "TypeSwitchStmt" and s.Assign.k == "AssignStmt": self.env[-1][s.Assign.Lhs[0].Name] = ["local", ts[0] if len(ts) == 1 else x]
                c.Comm and self.stmt(c.Comm); [self.stmt(b) for b in c.Body]; self.env.pop()
            self.env.pop()
        elif k == "FStmt": self.special(s, key)
    def special(self, s, key):
        old = self.ghosting; self.ghosting = old or s.Op not in ("outline", "critical", "proof", "defer", "go", "share"); self._special(s, key); self.ghosting = old
    def _special(self, s, key):
        op = s.Op
        if op == ":|": t = self.typ(s.Args[1]); self.env[-1][s.Args[0].Name] = ["local", t]; self.expr(s.Args[2]); return
        if self.R.extra["stmt"] and op in ("match", "proof") and key not in self.T: self.gate(s, f"{key} is registered, but raw_fe_control.go refuses it before its handler runs (Extra)")
        if op != "share": [self.expr(e) for e in s.Args]
        if s.spec: self.spec(s.spec, s)
        if op == "outline" and any(m.tuple or m.cond or m.wildcard for m in s.spec.measures): self.gate(s, "a termination measure of an outline that is not bare")
        if op == "defer": self.gate(s, "a defer of something that is not a call that runs")
        if s.use: self.use(s.use)
        for c in s.cases or []: self.env.append({}); c.pattern and self.pattern(c.pattern); [self.stmt(b) for b in c.body]; self.env.pop()
        if op in ("ghost", "outline"): [self.stmt(b) for b in s.Body]
        else: self.block(s.Body)

    # ---- lowering, over the same nodes once they have kinds
    def low(self, key, n):
        """key, written after the table of feLowering that lacks it."""
        head = key.split(":")[0]
        if head in ("fresh", "zero"): key = key.replace(":", " ", 1)
        elif key.startswith(("writes ", "makes ", "several ")): pass
        elif head in ("stmt", "assign"): key = "statement " + key
        elif key.startswith("!"): key = "inhale, exhale " + key[1:]
        else: key = "value " + key
        self.L.setdefault(key, n.line)
    def hold(self, n, what): what in self.R.gone or self.GL.setdefault(what, n.line)
    def scalar(self, t): u = self.under(t); return SCALAR.get(u[0]) if u else None
    def lowered(self, d):
        self.fn = d
        for f in (d.Recv or []) + d.Type.Params + d.Type.Results: self.store("Fresh", self.tval(f.Type), f)
        for f in d.Type.Results if d.Body else []: self.store("Zero", self.tval(f.Type), f)
        self.measured(d.spec, d)
        for kind, _, e in d.spec.clauses: self.assertion(e)
        if d.Body:
            if "pure" not in d.spec.flags: self.rewrite(d.Body); self.lblock(d.Body.List, bool(d.spec.measures))
            else:
                self.coding = False; to = self.tval(d.Type.Results[0].Type) if d.Type.Results else None
                for x in d.Body.List:
                    for e in x.Results or []: self.fit(e, to); self.value(e, to)
    def measured(self, s, d):
        for m in s.measures:
            if m.cond: self.hold(d, "a termination measure with a condition")
    def store(self, what, t, n):
        k = self.kind(t)
        if k in COLL and not self.sortable(t): self.hold(n, "a collection of structs, interfaces or other values without a solver sort")
        if self.scalar(t) or k in self.R.lowering[what]: return
        if k: self.low(f"{what.lower()}:{k}", n)
        else: self.unsure += 1
    def lblock(self, ss, total): [self.lstmt(s, total) for s in ss]
    def called(self, e):
        """The declared function that e calls, also behind reveal."""
        e = unparen(e); e = unparen(e.Args[0]) if e.Op == "reveal" else e
        return e if e.k == "CallExpr" and e.stem == "call" and e.callee else None
    def calling(self, x, inside):
        d = x.callee; pure = bool(d.spec) and "pure" in d.spec.flags; f = unparen(x.Fun)
        if d.channel: self.hold(x, "a call of a built-in member of a channel, such as Init")
        elif d.interface:
            if not self.R.through: self.hold(x, "a call through an interface: feLowering.Through is registered by nobody")
            if d.spec and (pure or d.spec.measures): self.hold(x, "a call of a pure interface method, or one with a measure")
        elif inside and not pure and not x.hoisted: self.hold(x, "a call that is not pure, inside an expression")
        params = [self.tval(p.Type) for p in d.Type.Params for _ in (p.Names or [0])]
        if pure and not d.interface:
            if self.reaches(d, d, set()) and not self.inductive(d): self.hold(x, "a call of a pure function with recursion that is no simple induction")
            if (not d.Body or "opaque" in d.spec.flags) and any(k == "requires" and self.kind(e.t) == "assertion" for k, _, e in d.spec.clauses): self.hold(x, "a call of a pure function that reads memory and has no visible body")
        if len(params) != len(x.Args) or params and params[-1] and params[-1][0] == "variadic": self.hold(x, "a call that forwards results, has a variadic parameter or names a method by its type")
        for a, t in zip(x.Args, params): self.fit(a, t)
        if (d.Recv or d.interface) and f.k == "SelectorExpr": self.value(f.X)
        for a, t in zip(x.Args, params + [None] * len(x.Args)): self.value(a, t)
        if not pure: [self.store("Fresh", self.tval(p.Type), x) for p in d.Type.Results]
    def inductive(self, d):
        m = d.spec.measures
        return bool(d.Body) and len(m) == 1 and bool(m[0].tuple) and not m[0].cond and not any(c is not d and self.reaches(c, d, set()) for c in self.calls.get(id(d), []))
    def fit(self, e, t):
        """feLowered.fits and jumpRun.converted: a value for a place of type t."""
        e = unparen(e); a, b = self.kind(e.t), self.kind(t)
        if e.t in (None, NIL) or not b or SCALAR.get(a, a) == SCALAR.get(b, b) or b == "variadic": return
        if b == "interface": self.boxable(e.t, e); self.proving(t, e)
        if b in self.R.lowering["Convert"]: return self.note("lowering", ("Convert",), [b], e)
        if e.t == UNTYPED or self.folded(e): return self.low("literal", e) if b in SIZES else None  # it takes the type of its place
        self.hold(e, "a value for a place of another type")
    def reaches(self, a, b, seen):
        """Whether calls of a, in its body or contract, lead to b."""
        if id(a) in seen: return False
        seen.add(id(a))
        return any(c is b or self.reaches(c, b, seen) for c in self.calls.get(id(a), []))
    # ---- raw_flow_rewrite.go: which calls it takes out of expressions, and what it refuses
    @staticmethod
    def nodes(_, n=None):
        yield n
        for k, v in list(n.__dict__.items()):
            if k in ("callee", "like", "m", "t"): continue
            for x in v if isinstance(v, list) else [v]:
                if isinstance(x, tuple): x = x[-1]
                if isinstance(x, N): yield from File.nodes(None, x)
    def runs(self, x):
        if x.k != "CallExpr" or x.stem != "call": return False
        d = x.callee
        if not d: self.hold(x, "a call of a closure in code: the rewriting knows functions and methods only"); return False
        return not d.spec or "pure" not in d.spec.flags
    def makes(self, e):
        """flowShared.makes: whether e itself makes memory."""
        if e.k == "UnaryExpr" and e.Op == "&" and unparen(e.X).k == "CompositeLit" or e.k == "CallExpr" and e.stem in ("call:new", "call:make"): return True
        if e.k == "CompositeLit" and self.kind(e.t) in ("slice", "ghostslice", "gomap"): return True
        return e.k in ("CallExpr", "UnaryExpr", "CompositeLit") and self.has("Makes", self.keys(e))
    def runcalls(self, e): return any([self.runs(x) or self.makes(x) for x in self.nodes(None, e)])
    def hoist(self, e):
        if not self.runcalls(e): return
        self.flowed(e)
        if e.k == "ParenExpr" or e.k == "UnaryExpr" and e.Op not in ("&", "<-"): return self.hoist(e.X)
        if e.k == "BinaryExpr":
            if e.Op in ("&&", "||") and self.runcalls(e.Y): self.hold(e, "a call or an allocation that only runs if the left operand of && or || asks for it")
            self.hoist(e.X); return self.hoist(e.Y)
        lit = unparen(e.X) if e.k == "UnaryExpr" and unparen(e.X).k == "CompositeLit" else e
        if lit.k == "CompositeLit":
            for x in lit.Elts: self.hoist(x.Value) if x.k == "KeyValueExpr" else self.hoist(x)
            return
        if e.k == "CallExpr": self.arguments(e); e.hoisted = True; return
        self.hold(e, "a call or an allocation inside an index, a field or a form")
    def arguments(self, x):
        if self.runcalls(x.Fun): self.hold(x, "a call or an allocation inside an index, a field or a form")
        for a in x.Args: self.hoist(a)
    def spread(self, s, values):
        x = unparen(values[0])
        if len(values) == 1 and self.pair(x): self.flowed(s); return [self.hoist(y) for y in (x.X, x.Index) if y]
        if len(values) != 1 or x.k != "CallExpr" or not self.runs(x): return self.hold(s, "several variables with one value that is no call, map element, receive or type assertion")
        self.arguments(x); x.hoisted = True
    def pair(self, x):
        """flowShared.valueAndOK: the forms of v, ok := e."""
        return x.k == "IndexExpr" and self.kind(unparen(x.X).t) in ("gomap", "dict") or x.k == "UnaryExpr" and x.Op == "<-" or x.k == "TypeAssertExpr" and bool(x.Type)
    def flowed(self, n): self.lines.append(("flow", n.line))
    def rewrite(self, s, loop=False):
        k, R = s.k, lambda x: x and self.rewrite(x, loop)
        if k == "BlockStmt": [R(x) for x in s.List]
        elif k == "LabeledStmt": R(s.Stmt)
        elif k == "DeclStmt":
            for v in s.Decl.Specs:
                if len(v.Names or [0]) != 1: self.flowed(s)
                if v.Values: self.spread(s, v.Values) if len(v.Values) != len(v.Names) else [self.hoist(e) for e in v.Values]
        elif k == "AssignStmt":
            if any([self.runcalls(e) for e in s.Lhs]): self.hold(s, "a call or an allocation in what is assigned to")
            if len(s.Lhs) != 1 or s.Tok not in ("=", ":="): self.flowed(s)
            if len(s.Lhs) != 1 and any(unparen(e).k != "Ident" for e in s.Lhs): self.hold(s, "several assignments, one to something that is not a variable")
            self.spread(s, s.Rhs) if len(s.Lhs) != len(s.Rhs) else [self.hoist(e) for e in s.Rhs]
        elif k == "ExprStmt":
            x = unparen(s.X)
            if x.k == "CallExpr" and self.runs(x): self.arguments(x)
        elif k == "ReturnStmt" and s.Results:
            names = [x.Name if x else "" for f in self.fn.Type.Results for x in (f.Names or [None])]
            if len(names) > 1 and len(s.Results) == 1: return self.spread(s, s.Results)
            for i, e in enumerate(s.Results):
                self.hoist(e)
                if any(x.k == "Ident" and x.Name in names[:i] and x.Name != "_" for x in self.nodes(None, e)): self.hold(s, "a return that reads a result it assigns first")
        elif k == "IfStmt":
            if s.Init and self.runcalls(s.Cond): self.hold(s, "a call or an allocation after an initializer")
            R(s.Init); self.hoist(s.Cond); R(s.Body); R(s.Else)
        elif k == "SwitchStmt":
            self.flowed(s); R(s.Init)
            if s.Tag: s.Init and self.runcalls(s.Tag) and self.hold(s, "a call or an allocation after an initializer"); self.hoist(s.Tag)
            for c in s.Cases:
                if any([self.runcalls(e) for e in c.List]): self.hold(c, "a call or an allocation in a case of a switch")
                if self.leaves(c.Body): self.hold(c, "a break or fallthrough of a switch")
                [R(x) for x in c.Body]
        elif k in ("ForStmt", "RangeStmt"):
            R(s.Init)
            if s.Cond and self.runcalls(s.Cond): self.hold(s, "a call or an allocation in the condition of a loop")
            if k == "RangeStmt": self.flowed(s); self.hoist(s.X)
            self.rewrite(s.Body, True); s.Post and self.rewrite(s.Post, True)
            for x in self.nodes(None, s.Body):
                if x.k == "GoStmt": self.hold(x, "a go statement in a loop")
                if x.k == "FStmt" and x.Op not in ("ghost", "assert", ":|", "share") and "stmt:" + x.Op not in self.R.lowering["Writes"]: self.low("writes stmt:" + x.Op, x)
        elif k == "DeferStmt":
            self.flowed(s); x = s.Call; f = unparen(x.Fun)
            if loop: self.hold(s, "a defer in a loop")
            if not self.runs(x): return self.hold(s, "a defer of something that is not a call that runs")
            self.arguments(x)
            if f.k == "SelectorExpr" and not (x.callee.Recv and unparen(x.callee.Recv[0].Type).k == "StarExpr" and self.kind(unparen(f.X).t) == "pointer"): self.hold(s, "a defer of a method whose receiver is not a pointer")
        elif k == "FStmt" and s.Op == "ghost": R(s.Body[0])
        elif k == "FStmt" and not s.cases and not s.use: [R(x) for x in s.Body or []]
    def leaves(self, ss):
        for s in ss:
            if s.k == "BranchStmt" and (s.Tok == "break" and not s.Label or s.Tok == "fallthrough"): return True
            if s.k in ("ForStmt", "RangeStmt", "SwitchStmt", "TypeSwitchStmt", "SelectStmt"): continue
            below = [x for x in (s.List or []) + (s.Body if isinstance(s.Body, list) else [s.Body]) + [s.Else, s.Stmt] if isinstance(x, N)]
            if self.leaves(below): return True
        return False
    def equal(self, a, b): return self.typedas(N("BinaryExpr", b.line, Op="==", X=a, Y=b), BOOL)
    def typedas(self, n, t): n.t = t; return n
    def ranged(self, s, total):
        """The len, the elements and the comparison that raw_flow_range.go makes of a range."""
        self.value(s.X); over = N("Ident", s.line, Name="$range"); over.t = unparen(s.X).t; u = self.under(over.t)
        if not u or u[0] not in ("array", "slice"): self.unsure += u is None; return
        n = N("CallExpr", s.line, Fun=N("Ident", s.line, Name="len"), Args=[over], stem="call:len"); n.t = INT; self.value(n)
        if len(s.Lhs) > 1 and unparen(s.Lhs[1]).Name != "_":
            i = N("BasicLit", s.line, Kind="int", Value="0"); i.t = UNTYPED
            e = N("IndexExpr", s.line, X=over, Index=i); e.t = u[1]; self.value(e)
            v = N("Ident", s.line, Name="$element"); v.t = u[1]
            q = N("Form", s.line, Op="===", stem="bin:===", Args=[v, e]); q.t = BOOL; self.value(q)
            if s.Tok == ":=": self.store("Fresh", u[1], s)
    def lstmt(self, s, total):
        k, key = s.k, "stmt:" + self.key(s); do = lambda x: x and self.lstmt(x, total); self.coding = True
        if k == "BlockStmt": return self.lblock(s.List, total)
        if key in self.R.lowering["Stmts"]:
            self.note("lowering", ("Stmts",), [key], s)
            if k == "FStmt" and s.Op in ("fold", "unfold"): [self.held(unparen(a)) for a in s.Args]
            elif k == "FStmt" and s.Op in ("assume", "inhale", "exhale"): [self.walked(a) for a in s.Args]; s.Op == "assume" and sum(x.Op == "acc" or x.stem == "call:pred" for a in s.Args for x in self.nodes(None, a)) > 1 and self.hold(s, "several accesses in one assume")
            elif k == "FStmt": [self.value(a) for a in s.Args if self.kind(unparen(a).t) != "assertion"]
            elif k == "GoStmt":
                x = self.called(s.Call)
                if x and not x.callee.interface: self.calling(x, False)
                else: self.hold(s, "a go statement with something other than a declared function or method")
            elif k == "SendStmt": self.value(s.Chan); self.value(s.Value)
            for b in s.Body if isinstance(s.Body, list) else []: do(b)
            return
        if k in ("EmptyStmt",): return
        if k == "LabeledStmt": return do(s.Stmt)
        if k == "BranchStmt": return self.low(key, s) if s.Tok in ("goto", "fallthrough") else None
        v = [s.X] if k == "ExprStmt" else s.Rhs if k == "AssignStmt" and s.Tok in ("=", ":=") and all(unparen(e).k == "Ident" for e in s.Lhs) else s.Decl.Specs[0].Values if k == "DeclStmt" and len(s.Decl.Specs) == 1 else None
        if v and len(v) == 1 and len(s.Lhs or s.Decl and s.Decl.Specs[0].Names or []) == 2 and self.pair(unparen(v[0])):
            x = unparen(v[0]); ks = self.keys(x)
            if self.has("Several", ks): self.note("lowering", ("Several",), ks, x); self.limits(x)
            else: self.low("several " + ks[0], x)
            return self.below(x)
        x = self.called(v[0]) if v and len(v) == 1 else None
        if x and (k == "ExprStmt" or not (x.callee.spec and "pure" in x.callee.spec.flags)): return self.calling(x, False)
        if k == "ReturnStmt":
            if len(s.Results) == 1 and unparen(s.Results[0]).hoisted: return self.calling(unparen(s.Results[0]), False)
            to = [self.tval(f.Type) for f in self.fn.Type.Results for _ in (f.Names or [0])]
            for e, t in zip(s.Results, to + [None] * len(s.Results)): self.fit(e, t); self.value(e, t)
            return
        if k == "DeclStmt":
            vs = s.Decl.Specs
            for v in vs:
                if v.Values and len(v.Values) != len(v.Names) and self.called(v.Values[0]): self.calling(self.called(v.Values[0]), False)
                else:
                    for e in v.Values or []: t = self.tval(v.Type) if v.Type else None; self.fit(e, t); self.value(e, t)
                for x in v.Names or []:
                    if x.mem: self.note("lowering", ("Declares",), ["mem"], x); self.content(x.t, x); len(v.Values or []) == 1 and self.moved(v.Values[0], x.t)
                if v.Type and not v.Values and v.Names: self.store("Zero", self.tval(v.Type), v)
            return
        if k in ("AssignStmt", "IncDecStmt"):
            left = [unparen(e) for e in (s.Lhs or [s.X])]
            if k == "AssignStmt":
                if s.Tok not in ("=", ":="): self.value(self.typedas(N("BinaryExpr", s.line, Op=s.Tok[:-1], X=left[0], Y=s.Rhs[0]), left[0].t))
                elif len(left) != len(s.Rhs) and self.called(s.Rhs[0]): self.calling(self.called(s.Rhs[0]), False)
                else:
                    for e, to in zip(s.Rhs, left):
                        self.fit(e, to.t); self.value(e, to.t)
                        if to.k != "Ident" or to.mem: self.moved(e, to.t)
            for x in left:
                if s.Tok == ":=":
                    if x.mem: self.content(x.t, x)
                elif x.k != "Ident" or x.mem:
                    ks = self.keys(x)
                    if not any("assign:" + y in self.R.lowering["Stmts"] for y in ks): self.low("assign:" + ks[0], s)
                    else: self.cell(x); self.below(x)
                elif k == "IncDecStmt" and self.scalar(x.t) != "int" and x.t: self.low(f"{key} of {self.kind(x.t)}", s)
            return
        if k == "IfStmt": do(s.Init); self.value(s.Cond); do(s.Body); do(s.Else); return
        if k in ("ForStmt", "RangeStmt"):
            if k == "RangeStmt": self.ranged(s, total)
            do(s.Init); s.Cond and self.value(s.Cond); do(s.Post); [self.assertion(e) for _, _, e in s.spec.clauses]
            for m in s.spec.measures:
                if m.cond or not m.wildcard and not (len(m.tuple) == 1 and self.scalar(unparen(m.tuple[0]).t) == "int"): self.hold(s, "a loop measure that is not one integer")
            if total and not s.spec.measures: self.hold(s, "a loop without a measure in a function with one")
            return do(s.Body)
        if k == "ExprStmt": return self.value(s.X)
        if k == "FStmt" and s.Op in ("ghost", "assert"):
            [self.assertion(e) for e in s.Args]; return self.lblock(s.Body, total)
        if k == "SwitchStmt":
            do(s.Init); s.Tag and self.value(s.Tag)
            for c in s.Cases: [self.value(self.equal(unparen(s.Tag), e) if s.Tag else e) for e in c.List]; self.lblock(c.Body, total)
            return
        if k == "DeferStmt" and "stmt:$deferred" in self.R.lowering["Stmts"]: x = self.called(s.Call); return x and self.calling(x, False)
        self.low(key, s)
        for c in (s.Cases or []) + (s.cases or []): self.lblock(c.Body or c.body or [], total)
        if isinstance(s.Body, list): self.lblock(s.Body, total)
        elif s.Body: do(s.Body)
    def args(self, x):
        for a in x.Args or []: self.value(a)

    def keys(self, e):
        """feLowered.keys: the most specific first. An operand kind that is not known is written ?."""
        first = lambda stem, x: [f"{stem}:{self.kind(unparen(x).t) or '?'}", stem]
        k = e.k
        if m := self.mem(e): return [m]
        if k == "UnaryExpr" and e.Op == "&":
            x = unparen(e.X)
            if x.k == "CompositeLit": return first("un:&lit", x)
            if self.mem(x): return ["un:&:mem"]
        if k == "BinaryExpr" and e.Op in ("==", "!=") and (self.kind(unparen(e.Y).t) == "interface" or unparen(e.X).t == NIL): return first("bin:" + e.Op, e.Y)
        if k == "Form" and e.Op in ("===", "!==") and self.kind(unparen(e.Args[1]).t) == "interface": return first(e.stem, e.Args[1])
        if k == "CallExpr":
            if e.stem == "call:conversion": return [f"{e.stem}:{self.kind(e.t) or '?'}", e.stem]
            if e.stem == "call:pred": return [e.stem]
            if e.stem != "call" and e.Args: return [f"{e.stem}:{self.kind(self.tval(e.Args[0]) if e.stem in ('call:new', 'call:make') else unparen(e.Args[0]).t) or '?'}", e.stem]
            return ["call"]
        if k in ("BinaryExpr", "UnaryExpr"): return first(("bin:" if k[0] == "B" else "un:") + e.Op, e.X)
        if k == "StarExpr": return first("un:*", e.X)
        if k in ("SelectorExpr", "IndexExpr", "SliceExpr"): return first({"S": "sel", "I": "index"}[k[0]] if k != "SliceExpr" else "slice", e.X)
        if k == "CompositeLit": return [f"lit:{self.kind(e.t) or '?'}", "lit"]
        if k == "Form":
            if e.Op == "acc" and unparen(e.Args[0]).stem == "call:pred": return ["form:acc:pred"]
            return first(e.stem, e.Args[0]) if e.Args and e.Op != "?name" else [e.stem or "form:" + e.Op]
        return [{"Ident": "name", "BasicLit": "literal", "TypeAssertExpr": "assert type"}.get(k, k)]
    def mem(self, e):
        """feCheck.memory: the key of a place in the memory of a shared variable."""
        if e.k == "Ident": return "mem:name" if e.mem else None
        if e.k == "SelectorExpr" and self.kind(unparen(e.X).t) == "struct" and self.mem(unparen(e.X)): return "mem:sel"
        if e.k == "IndexExpr" and self.kind(unparen(e.X).t) == "array" and self.mem(unparen(e.X)): return "mem:index"
        return None
    def has(self, field, ks):
        table = self.R.lowering[field]; self.used |= set(ks)
        return any(k in table for k in ks) or ks[0].endswith(":?") and any(k.startswith(ks[0][:-1]) for k in table)

    def folded(self, e):
        """constInt: integer literals, constants and arithmetic on them."""
        e = unparen(e)
        if e.k == "BasicLit": return e.Kind in ("int", "rune")
        if e.far: return e.far == "const" and self.scalar(e.t) == "int"
        if e.k == "Ident": n = self.pkg.get(e.Name); return bool(n and n[0] == "const" and self.scalar(self.constant(n[1])) == "int")
        if e.k == "UnaryExpr": return e.Op in "+-^" and self.folded(e.X)
        return e.k == "BinaryExpr" and e.Op not in COMPARE + ("&&", "||") and self.folded(e.X) and self.folded(e.Y)

    def value(self, e, to=None):
        """to is the type of the place, which a nil takes."""
        e = unparen(e); ks = self.keys(e)
        if e.far:
            if e.t and not self.scalar(e.t): self.low(f"name:{self.kind(e.t)}", e)
            return
        if e.k == "Ident" and e.t == NIL:
            if to is None or to == NIL: self.unsure += 1
            else: self.store("Zero", to, e)
            return
        if self.makes(e):
            if not self.coding: self.hold(e, "an allocation inside a specification or a pure function")
            if self.has("Makes", ks): self.note("lowering", ("Makes",), ks, e); self.limits(e)
            elif not self.has("Values", ks): self.low("makes " + ks[0], e)
            if e.k != "CompositeLit" and e.stem != "call:make": self.content(self.tval(e.Args[0]) if e.k == "CallExpr" else None, e)
            elif e.t and self.under(e.t): self.content(self.under(e.t)[1], e)
            return self.below(unparen(e.X) if e.k == "UnaryExpr" else e)
        if e.k == "Ident" and not e.mem:
            if e.t and e.t[0] in ("func", "pred") and self.look(e.Name) and self.look(e.Name)[0] == "func": self.low("name:func", e)
            elif e.t and not self.scalar(e.t) and (self.pkg.get(e.Name) or [0])[0] == "const": self.low(f"name:{self.kind(e.t)}", e)
            return
        if self.has("Values", ks): self.note("lowering", ("Values",), ks, e); self.limits(e); self.cell(e); return self.below(e)
        if x := self.called(e): return self.calling(x, True)
        if self.scalar(e.t) == "int" and self.folded(e): return
        if e.k == "BasicLit": return self.low("literal", e)
        if e.k == "BinaryExpr" and (e.t is None or self.scalar(e.t)):
            a, b = unparen(e.X), unparen(e.Y)
            if e.Op in ("&&", "||"): self.value(a); return self.value(b)
            if e.Op in COMPARE + ARITH and (a.t is None or self.scalar(a.t)) and (b.t is None or self.scalar(b.t)):
                if e.Op in ("*", "/", "%") and not self.folded(b) and not (e.Op == "*" and self.folded(a)): self.hold(e, "a product, quotient or remainder of two unknowns")
                self.value(a); return self.value(b)
        if e.k == "UnaryExpr" and e.Op in "!-+" and (e.t is None or self.scalar(e.t)): return self.value(e.X)
        if e.k == "Form" and (e.t is None or self.scalar(e.t)) and (e.Op in ("==>", "?:", "===", "!==", "let") or e.Op == "old" and not e.label):
            if e.Op in ("===", "!==") and unparen(e.Args[0]).t and not self.scalar(unparen(e.Args[0]).t): self.low(ks[0], e)
            return [self.value(a) for a in e.Args][0]
        if e.stem == "call": return self.args(e) or self.low("call of a function value", e)
        related = any(k.startswith(ks[-1] + ":") for k in self.R.lowering["Values"]) or e.k in ("BinaryExpr", "UnaryExpr") or e.Op in ("===", "?:", "let", "old")
        self.low(ks[0] if related and not ks[0].endswith(":?") else ks[-1], e); self.below(e)
    def moved(self, e, t):
        """heapArrayMoved: the value of e, a place in memory, for memory that has an array in it."""
        def array(t, d=0):
            u = self.under(t); return bool(u) and (u[0] == "array" or u[0] == "struct" and d < 9 and any(array(self.tval(f.Type), d + 1) for f in u[1].Fields))
        def shared(x):
            x = unparen(x)
            if x.k == "SelectorExpr": return self.kind(unparen(x.X).t) in ("pointer", "gpointer") or shared(x.X)
            if x.k == "IndexExpr": return self.kind(unparen(x.X).t) in ("slice", "ghostslice", "variadic", "pointer", "gpointer") or self.kind(unparen(x.X).t) == "array" and shared(x.X)
            return x.k == "StarExpr" or x.k == "Ident" and bool(x.mem)
        if array(t) and shared(e): self.hold(e, "a whole array in memory that is copied to memory")
    INTS = frozenset("int int8 int16 int32 int64 rune uint uint8 byte uint16 uint32 uint64 uintptr untypedint".split())   # feIsInt: feIntBits and untypedint (raw_fe_types.go:86-89, :209-215)
    def sortable(self, t):
        """Whether a value of t can be an element or key of a collection, as native-parity-next 4967264 decides it.
        This is collItemOf (raw_coll_element.go:34-51), which is not one rule but two. A plain type (collPlain :19-30) takes
        collSort (raw_coll_lower.go:74-110): a Boolean, any integer, a string, a permission, a collection of a sortable, and a
        pointer or a ghost pointer as a heap ref. Any other type takes collPartOf (raw_coll_gomap.go:65-84), which has NO case
        for a permission or a float, so those are refused there even though collSort knows them: seq[perm] is admitted and
        struct{ p perm } is not. collPartOf: a Go map and a ghost pointer as a heap ref; a slice or a ghost slice as a heap slice,
        refused by heapCell unless every cell element is a pointer, a slice, a string, an integer or a Boolean (slice_elem);
        a string; a struct by collStructPart (:88-108), admitted when every FIELD is, each field by collPartOf again; the rest
        by the abstraction lane's sortOf (raw_abs_value.go:421-438): an integer, a Boolean, an interface, a pointer. collItemOf
        adds adt and domain by thSort, refused when that is nil (raw_th_adt.go). An array is in no case, so it is refused.
        Unknown counts as yes, so that the prediction stays an upper bound."""
        u = self.under(t); k = u[0] if u else None
        if k in COLL: return all(self.sortable(x) for x in u[1:])
        return self.coll_part(k, u, top=True)
    def coll_part(self, k, u, top=False):
        if k is None: return True
        if k in ("bool",) or k in self.INTS or k == "string": return True            # sortOf for int and bool (feScalar); string in collPartOf
        if k == "perm": return top                                                    # collSort knows it; collPartOf has no case for it, so a field of a struct is refused
        if k in ("interface", "pointer", "gomap", "gpointer"): return True          # sortOf for interface and pointer; gomap and gpointer are a heap ref in collPartOf
        if k in ("adt", "domain"): return top                                         # only collItemOf has them, by thSort
        if k in ("slice", "ghostslice"): return self.slice_elem(u[1])              # heapElemSort stops the run for anything but a scalar, a pointer, a slice or a string
        if k == "struct":
            fields = u[1].Fields
            return True if fields is None else all(self.coll_part(self.kind(f.t), self.under(f.t)) for f in fields)
        return False                                                                   # array, float, chan, func, pred, assertion, map: in no case
    def slice_elem(self, t):
        """Whether a value of t can be ONE CELL of a slice in memory: heapElemSort (raw_heap_cells.go:198-222).
        Admitted: a pointer (feIsPointer: pointer or gpointer), a slice or a ghost slice, a string, an integer, a Boolean.
        An array or a struct gets heapPlaceSort there and heapCell (:230-235) refuses it: "a struct or an array in memory is
        its fields or elements, not one cell". Everything else, a Go map, a float, a permission, falls to :220: "a cell of type
        %s is not in this slice". There is no case for a Go map: it is a heap ref in collPartOf, but not a cell here.
        Unknown counts as yes, so that the prediction stays an upper bound."""
        k = self.kind(t); u = self.under(t)
        if k is None: return True
        return k in ("bool", "string", "pointer", "gpointer", "slice", "ghostslice") or k in self.INTS   # gomap, float, perm: in no case, refused at :220
    def limits(self, e):
        """What a handler that has the key refuses all the same. REFUSALS has the text of each."""
        k, op = e.k, e.Op; X = unparen(e.X) if e.X else None; a = unparen(e.Args[0]) if k == "Form" and e.Args else None
        if self.kind(e.t) in COLL and not self.sortable(e.t): self.hold(e, "a collection of structs, interfaces or other values without a solver sort")
        if k == "CallExpr" and e.stem == "call:make" and self.kind(e.t) == "slice" and not all(self.folded(x) for x in e.Args[1:]): self.hold(e, "make with a length that is not a constant")
        if k == "SelectorExpr" and (self.kind(X.t) == "pointer" or self.mem(e)): self.direct(X.t, e)
        if k == "BinaryExpr" and op in ("==", "!=") and self.kind(X.t) == "pointer" and unparen(e.Y).t != NIL:
            u = self.under(self.under(X.t)[1])
            if u and u[0] == "struct" and not u[1].Fields: self.hold(e, "a comparison of pointers to a type of size zero")
        if k == "TypeAssertExpr" and e.Type:
            t = self.tval(e.Type)
            if self.kind(t) == "interface": self.hold(e, "a type assertion to an interface")
            else: self.boxable(t, e)
        if op in ("forall", "exists"):
            for v in e.Vars:
                t = self.tval(v.Type); u = self.under(t)
                if u and (u[0] in ("struct", "slice", "ghostslice") or u[0] == "array" and not self.scalar(u[1])): self.hold(v, "a quantifier over a struct, a slice or an array of structs")
                else: self.store("Fresh", t, v)
        if op == "unfolding" and e.t and not self.scalar(e.t): self.hold(e, "unfolding whose value is no integer or condition")
        if op == "range of": self.hold(e, "range of a dictionary")
        if op == "domain of" and self.kind(a.t) == "gomap": self.hold(e, "domain of a Go map")
        if op == "to dict" and self.kind(a.t) == "gomap": self.hold(e, "dict of a Go map")
    def direct(self, t, e):
        """fieldIndex: a field that the struct has itself and not from an embedded one."""
        u = self.under(t); u = self.under(u[1]) if u and u[0] == "pointer" else u
        if u and u[0] == "struct" and not any(x.Name == e.Sel.Name for f in u[1].Fields for x in (f.Names or [unparen(unparen(f.Type).X or f.Type).Sel or unparen(unparen(f.Type).X or f.Type)])): self.hold(e, "a promoted field or element in memory")
    def boxable(self, t, e):
        if t and not self.scalar(t) and self.kind(t) not in ("pointer", "interface"): self.hold(e, "an interface that holds something other than an integer, a condition or a pointer")
    def proving(self, t, n):
        """The interface that a type has to be shown to implement."""
        u = self.under(t)
        for f in (u[1].Methods if u and u[0] == "interface" and u[1] else []):
            if f.spec and (set(f.spec.flags) & {"pure", "atomic", "opensInvariants", "#backend"} or f.spec.measures): self.hold(n, "a proof for an interface method that is pure or must terminate")
            if not f.Names: self.proving(self.tval(f.Type), n)
    def fraction(self, e):
        e = unparen(e)
        if e.Op in ("writePerm", "noPerm") or e.Name == "_": return True
        return e.k == "BinaryExpr" and e.Op == "/" and self.folded(e.X) and self.folded(e.Y) or self.folded(e)
    def cell(self, e):
        """heapAddressOf and heapElemSort, for &x, a read, a store or an acc that the heap lane handles."""
        k = e.k
        if k == "Form" and e.Op == "acc":
            x = unparen(e.Args[0]); u = self.under(x.t); return self.content(u[1] if u and u[0] == "pointer" else None, e)
        if self.mem(e) or k == "StarExpr" or k == "SelectorExpr" and self.kind(unparen(e.X).t) == "pointer" or k == "IndexExpr" and self.kind(unparen(e.X).t) in ("slice", "pointer", "ghostslice"): self.content(e.t, e)
    def content(self, t, n):
        """heapElemSort: what a cell can hold. A struct or an array is held part by part."""
        kind, u = self.kind(t), self.under(t)
        if kind == "struct":
            for f in u[1].Fields: self.content(self.tval(f.Type), n)  # a struct cannot hold itself
            return
        if kind == "array": return self.content(u[1], n)
        if kind and not self.scalar(t) and kind not in ("pointer", "gpointer", "slice", "ghostslice"): self.hold(n, "memory that holds a value of this kind")
    def below(self, e):
        k = e.k
        if k == "BinaryExpr": self.value(e.X, unparen(e.Y).t); self.value(e.Y, unparen(e.X).t)
        elif self.mem(e): return  # the handler starts from the reference
        elif k == "SliceExpr": self.mem(unparen(e.X)) or self.value(e.X); [self.value(x) for x in (e.Low, e.High, e.Max) if x]
        elif k == "UnaryExpr" and e.Op == "&":
            x = unparen(e.X)
            if x.k in ("SelectorExpr", "IndexExpr") and not self.mem(x): self.value(x.X) if not self.mem(unparen(x.X)) else None
            elif x.k == "StarExpr": self.value(x.X)
        elif k == "UnaryExpr" or k in ("StarExpr", "TypeAssertExpr"): self.value(e.X)
        elif k == "SelectorExpr": e.X.k == "Ident" and self.istype(e.X) or self.value(e.X)
        elif k == "IndexExpr": self.value(e.X); self.value(e.Index)
        elif k == "CallExpr":
            if e.stem not in ("call:new", "call:make"): self.args(e)
        elif k == "CompositeLit":
            u = self.under(e.t); one = u[1] if u and len(u) > 1 and u[0] not in ("struct", "adt") else None
            fields = {y.Name: f.Type for f in (u[1].Fields or []) for y in f.Names} if u and u[0] == "struct" else {}
            for i, x in enumerate(e.Elts):
                kv = x.k == "KeyValueExpr"; name = x.Key.Name if kv else None if i >= len(fields) else list(fields)[i]
                t = self.tval(fields[name]) if name in fields else one; x = x.Value if kv else x
                if unparen(x).Name == "_": continue
                if x.k == "CompositeLit" and x.Type is None:
                    x.t = x.t or t
                    if self.makes(x): self.value(x)
                    else: self.below(x)
                else: self.fit(x, t); self.value(x, t)
        elif k == "Form":
            if e.Op == "unfolding": return self.value(e.Args[1])
            if e.Op not in ("acc", "func", "?name"): [self.value(a) for a in e.Args]
            for c in e.cases or []: self.value(c.value)
    def held(self, e):
        """The values that a permission or an instance reads: arguments, amount, and what an address starts from."""
        if e.Op == "acc":
            x = unparen(e.Args[0])
            if x.stem == "call:pred":
                if len(e.Args) > 1 and not self.fraction(e.Args[1]): self.hold(e, "a predicate amount that is not a constant fraction")
            else:
                [self.value(a) for a in e.Args[1:] if unparen(a).Name != "_"]
                kind = self.kind(x.t)
                if kind in ("slice", "ghostslice"):
                    # form:acc:slice (raw_heap_quantified_lower.go:34, heapAccSlice :347): the amount, then the cells of
                    # ONE element by heapLeaves (heapSliceCells :337), so a struct element is held field by field.
                    u = self.under(x.t); self.content(u[1] if u else None, e)
                elif kind not in (None, "pointer", "gpointer"):   # heapLocOf passes feIsPointer: pointer or gpointer (raw_fe_types.go:221, raw_heap_cells.go:62)
                    self.hold(e, "acc of a %s, which is not a pointer" % ("Go map" if kind == "gomap" else "struct, array, interface or other value"))
            if x.stem == "call:pred": return self.held(x)
            if x.k == "UnaryExpr" and x.Op == "&":
                x = unparen(x.X)
                if x.k == "SelectorExpr" and (self.mem(x) or self.kind(unparen(x.X).t) in ("pointer", "gpointer")): self.direct(unparen(x.X).t, x)   # heapBase takes both (raw_heap_cells.go:140)
                if self.mem(x): return self.value(x.Index) if x.k == "IndexExpr" else None
            if x.k == "IndexExpr": self.value(x.Index)
            return self.value(x.X if x.k in ("SelectorExpr", "IndexExpr") else x)
        if e.k == "CallExpr":
            f = unparen(e.Fun)
            if f.k == "SelectorExpr" and not self.istype(f.X) and (f.X.k != "Ident" or (self.look(f.X.Name) or [0])[0] != "import"): self.value(f.X)
            elif f.k == "CompositeLit": self.below(f)
            self.args(e)
    def walked(self, e):
        old, self.coding = self.coding, False; self._walked(e); self.coding = old
    def assertion(self, e):
        old, self.coding = self.coding, False; self._assertion(e); self.coding = old
    def _walked(self, e):
        """absWalk.walk: an assertion inside a predicate, assume, inhale or exhale."""
        e = unparen(e)
        if e.t is not None and self.kind(e.t) != "assertion": return self.value(e)
        if e.k == "BinaryExpr" and e.Op == "&&": self.walked(e.X); return self.walked(e.Y)
        if e.Op == "==>": self.value(e.Args[0]); return self.walked(e.Args[1])
        if e.Op == "?:": self.value(e.Args[0]); self.walked(e.Args[1]); return self.walked(e.Args[2])
        if e.Op == "acc":
            if unparen(e.Args[0]).stem != "call:pred" and not self.R.cells: self.hold(e, "acc of a location in a predicate, assume, inhale or exhale: absLocations is not set")
            elif unparen(e.Args[0]).stem != "call:pred": self.cell(e)
            return self.held(e)
        if e.stem == "call:pred": return self.held(e)
        self.hold(e, "another assertion in a predicate, assume, inhale or exhale")
    def _assertion(self, e):
        e = unparen(e); ks = self.keys(e)
        if self.has("Inhale", ks) and self.has("Exhale", ks):
            if ks[0] != "form:acc:pred" and e.Op == "acc": self.cell(e)
            return self.held(e)
        if e.t is not None and self.kind(e.t) != "assertion" or e.t is None and e.Op not in ("acc", "--*"): return self.value(e)
        if e.k == "BinaryExpr" and e.Op == "&&": self.assertion(e.X); return self.assertion(e.Y)
        if e.Op == "==>": self.value(e.Args[0]); return self.assertion(e.Args[1])
        self.low("!" + ks[0], e); self.held(e)


CHANNEL = {"IsChannel": (0, "pred"), "SendChannel": (0, "pred"), "RecvChannel": (0, "pred"), "Closed": (0, "pred"), "ClosureDebt": (3, "pred"), "Token": (1, "pred"), "BufferSize": (0, "int"),  # absChannelMember
           "SendGivenPerm": (0, "perm"), "SendGotPerm": (0, "perm"), "RecvGivenPerm": (0, "perm"), "RecvGotPerm": (0, "perm"), "Init": (2, None), "CreateDebt": (3, None), "Redeem": (1, None)}
BASIC = set("bool string perm integer int int8 int16 int32 int64 rune uint uint8 byte uint16 uint32 uint64 uintptr float32 float64".split())
STMT = {"BlockStmt": "block", "EmptyStmt": "empty", "DeclStmt": "declaration", "ExprStmt": "expression", "IfStmt": "if", "ForStmt": "for", "RangeStmt": "range",
        "ReturnStmt": "return", "LabeledStmt": "label", "SendStmt": "send", "GoStmt": "go", "DeferStmt": "defer", "SwitchStmt": "switch", "TypeSwitchStmt": "type switch", "SelectStmt": "select"}


# ---------------------------------------------------------------- packages: raw_flow_packages.go, raw_flow_imports.go

class Unresolved(Exception): pass
class Broken(Exception):
    """An import, at any depth, that is unresolved or in a cycle. issues are the (line, kind) of the package itself."""
    def __init__(self, issues=()): self.issues = set(issues)


class Verdict:
    """A file whose errors in syntax or imports decide it, before anything is typed."""
    def __init__(self, issues, sites):
        self.T, self.L, self.GL, self.unsure, self.lines, self.memory, self.used = {}, {}, {}, 0, [("flow" if len(issues) else "frontend", l) for l, _ in issues], False, set()
        self.GT = {} if issues == sites else {"an error of syntax or import that upstream does not have there": min(issues)[0]}


class Loader:
    """flowLoad for one file of the corpus, as the survey calls the command: without -I, so with the -I of the file only."""
    def __init__(self, R, G, path):
        self.R, self.G, self.units, self.order, self.gates = R, G, {}, [], {}
        src = path.read_bytes().decode("utf-8"); self.inc = []
        for m in re.finditer(r"##\((.*)\)", src):
            w = m[1].split()
            for a, b in zip(w[::2], w[1::2] + [None]):
                if a != "-I" or b is None: self.gates["an option other than -I"] = src.count("\n", 0, m.start()) + 1
                else: self.inc.append(path.parent / b)
        self.main = self.read([path], None)
    def gate(self, what, line=1): self.gates.setdefault(what, line)
    def read(self, paths, home):
        trees, shared, links = [], [], []
        for p in paths:
            P = Parser(self.G, p.read_bytes().decode("utf-8")); trees.append(P.file()); shared += P.shared
            for d in trees[-1].Decls:
                if d.k == "GenDecl" and d.Tok == "import":
                    for alias, path, line in d.names:
                        if alias == "." and len(paths) > 1: self.gate("an unqualified import in a package of several files", line)
                        links.append([alias, path, line, None])
        issues = []
        for x in links:
            try: x[3] = self.imported(x[1], x[2])
            except Unresolved: issues.append((x[2], "type_error" if x[0] else "parser_error"))
            except Broken: issues.append((x[2], "type_error"))
        if issues: raise Broken([i for i in issues if i[1] == "parser_error"] or issues)
        tree = trees[0]; tree.Decls = [d for t in trees for d in t.Decls if not (d.k == "GenDecl" and d.Tok == "import")]
        u = dict(tree=tree, shared=shared, clause=tree.Name, links=[x for x in links if x[3]], main=home is None)
        self.order.append(u); return u
    def imported(self, path, line):
        d = next((i / path for i in self.inc if (i / path).is_dir()), None)
        if d is None:
            if path in self.R.stubs: return self.gate("an import of a stub or of Go files", line)
            raise Unresolved
        d = d.resolve(); files = sorted(d.glob("*.gobra"))
        if any(not f.name.endswith("_test.go") for f in d.glob("*.go")): return self.gate("an import of a stub or of Go files", line)
        if not files: raise Unresolved
        if d in self.units:
            if self.units[d] is None: raise Broken
            return self.units[d]
        clauses = {next((a.lit for t, a in zip(ts, ts[1:]) if t.kind == "package"), "") for ts in (self.G.lex(f.read_bytes().decode("utf-8")) for f in files)}
        if len(clauses) > 1: raise Unresolved
        self.units[d] = None
        try: self.units[d] = self.read(files, d)
        except Stop as e:
            del self.units[d]
            if e.line: raise Broken from None  # a syntax error there is a type error at the import
            raise
        except Broken: del self.units[d]; raise
        return self.units[d]
    def check(self):
        names = lambda n: [x.Name for x in File.nodes(None, n) if x.k == "Ident"]
        own = collections.Counter(d.Name.Name for u in self.order for d in u["tree"].Decls if d.k == "FuncDecl")
        named = collections.Counter(x for u in self.order for d in u["tree"].Decls for x in names(d)) - own
        types = {}
        for u in self.order:
            for d in u["tree"].Decls:
                if d.k == "FuncDecl" and not u["main"] and "pure" not in d.spec.flags and not named[d.Name.Name]: d.Body = None
                for t in d.Specs or [] if d.k == "GenDecl" and d.Tok == "type" else []:
                    if types.setdefault(t.Name.Name, u) is not u: self.gate("a type of one name in two packages", t.line)
                if not u["main"] and any(n.k in ("Member", "InterfaceType") or n.k == "Form" and n.Op in ("adt", "domain", "func") for n in File.nodes(None, d)):
                    self.gate("a predicate, implementation, interface, ADT, domain or closure in an imported package")
            links = [(alias or v["clause"], v["file"]) for alias, _, _, v in u["links"] if alias != "."]
            u["file"] = File(self.R, u["tree"], u["shared"], links, [v["file"] for alias, _, _, v in u["links"] if alias == "."], [v["file"] for v in self.order if "file" in v])
        f = self.main["file"]
        for u in self.order[:-1]:
            for name in ("T", "L", "GT", "GL"):
                for k in getattr(u["file"], name): getattr(f, name).setdefault(k, 1)  # the line is in the other package
            f.unsure += u["file"].unsure; f.used |= u["file"].used
        for k, v in self.gates.items():
            if k not in self.R.gone: f.GT.setdefault(k, v)
        return f


# ---------------------------------------------------------------- report

CORE_FORMS = ("form:reveal", "bin:==>", "form:?:", "bin:===", "bin:!==", "form:old", "form:old[]", "form:writePerm", "form:noPerm", "form:forall", "form:exists", "form:let", "name", "call")
COLL, ABS, THEORY = ("seq", "set", "mset", "dict", "option"), ("chan", "interface", "pred", "func", "assertion"), ("adt", "domain")


def owner(key, lowering):
    """The lane that CONTRACT.md gives a construct to. A star marks a key that no document names."""
    table, _, k = key.partition(" ") if lowering else ("", "", key)
    if table == "inhale,": k = k.split(" ", 1)[1]
    parts = k.split(":"); kind = parts[-1]
    if "gomap" in parts or k == "type:map" or table in ("fresh", "zero") and k == "gomap": return "collections"
    if k == "form:forall:assertion": return "heap"
    if table == "member" or parts[0] == "member":
        return {"@": "heap", "pkgInvariant": "flow", "importRequires": "flow", "friendPkg": "integrator"}.get(kind, "abstraction")
    if k == "call of a function value": return "abstraction"
    if k.startswith(("form:func", "form:as", "form:implements", "stmt:proof", "stmt:critical", "stmt:go", "stmt:send", "stmt:package", "stmt:apply", "bin:--*", "writes", "form:typeOf", "form:type", "form:isComparable", "assert type", "type:pred", "type:interface", "stmt:select", "stmt:fold", "stmt:unfold", "un:<-", "call:close", "form:before", "stmt:refute", "stmt:assert by")): return "abstraction"
    if k.startswith(("form:match", "form:?name", "stmt:match", "type:adt", "type:domain", "form:forall", "form:exists")) or kind in THEORY: return "solver"
    if k.startswith(("form:domain of", "form:range of")) or kind in COLL: return "collections"
    if k == "stmt:openDupPkgInv": return "flow"
    if k.startswith(("form:low", "form:rel", "stmt:outline")): return "integrator"
    if k.startswith(("stmt:range", "stmt:switch", "stmt:type switch", "stmt:defer", "stmt:goto", "stmt:fallthrough")): return "flow"
    if k == "stmt::|": return "types"
    if k.startswith("form:acc"): return "abstraction" if kind in ("pred", "assertion") else "heap" if lowering else "types"
    if k.startswith(("stmt:share", "type:gpointer", "type:ghost slice")): return "heap" if k == "stmt:share" else "types"
    if kind in ABS: return "abstraction"
    if not lowering: return "types"
    if table == "writes": return "flow"
    if kind in ("struct", "array") and not k.startswith(("un:&", "slice:")): return "types"  # values that are not in memory
    if k in ("call", "stmt:expression", "form:reveal", "literal") or k.startswith(("form:?:", "form:let", "form:old", "name:func", "bin:===", "bin:!==")): return "frontend"
    if k.startswith(("bin:", "un:")) and kind in ("int", "bool", "untypedint"): return "frontend"
    if k.startswith("call:conversion") or kind in SIZES or k.startswith("call:len:string"): return "types *"
    return "heap"


SIZES = set("string int8 int16 int32 int64 rune uint uint8 byte uint16 uint32 uint64 uintptr float32 float64 untypedfloat perm type".split())


def gate_owner(g):
    """The lane whose source has the refusal, except where another has to act."""
    for text, lane in (("Through", "abstraction"), ("interface method", "abstraction"), ("option", "integrator"), ("import", "flow"), ("mayInit", "integrator"), ("function value", "abstraction"), ("product", "solver"),
                       ("the predeclared type any", "abstraction"), ("the predeclared type error", "abstraction"), ("Invariant", "abstraction"), ("PredTrue", "abstraction"), ("append", "types *"), ("copy", "types *"),
                       ("absLocations", "abstraction"), ("another assertion", "abstraction"), ("covers", "abstraction"), ("not Go's", "collections"), ("go statement", "abstraction"), ("(Extra)", "frontend")):
        if text in g: return lane
    if "divergences" in g: return "integrator"
    m = re.match(r"raw_([a-z]+)_", REFUSALS.get(g, ("raw_fe_",))[0])
    return OWNER[m[1]]


def before(out):
    """The files without a known obstacle in the last committed KEYS.md, and its commit."""
    here = pathlib.Path(__file__).resolve().parent
    git = lambda *a: subprocess.run(["git", "-C", str(here), *a], capture_output=True, text=True).stdout
    text = git("show", "HEAD:./KEYS.md")
    part = text.partition("## Files that need nothing more")[2].partition("\n## ")[0]
    return {p for l in part.splitlines() if l.startswith("**") for p in re.findall(r"`([^`]+)`", l)}, git("log", "-1", "--format=%h", "--", "KEYS.md").strip()


LANES = ["types", "collections", "heap", "abstraction", "solver", "flow"]


def first_run(F, ready, rows, source):
    """FIRST_RUN.txt: the files without a known obstacle, in the order to run them."""
    want, sites = {r["path"]: r["expected"] for r in rows}, {r["path"]: {s["line"] for s in r["sites"]} for r in rows}
    def lane(p):
        """Whose handler takes most of the nodes, on the annotated lines if it takes any there."""
        for lines in (sites[p], None):
            n = collections.Counter(l for l, line in set(F[p].lines) if l != "frontend" and (lines is None or line in lines))
            if n: return max(LANES, key=lambda l: n[l])
        return "frontend"
    heap = {p for p in ready if F[p].memory or any(l == "heap" for l, _ in F[p].lines)}
    groups = [("type errors: parsing and typing alone decide them", [p for p in ready if want[p] in ("type-error", "parser-error")]),
              ("must verify, and use no memory", [p for p in ready if want[p] == "verified" and p not in heap]),
              ("must fail to verify", [p for p in ready if want[p] == "verification-failure"]),
              ("the rest: must verify, and use memory", [p for p in ready if want[p] == "verified" and p in heap])]
    w = ["# The files without a known obstacle, in the order to run them first. Generated by keys.py: a prediction, not a result.",
         f"# Read from {source}. For: goproof-parity survey -files FIRST_RUN.txt",
         "# One file per line below regressions/: the path, a tab, and the lane to ask first if the verdict is wrong.",
         "# In each group: files whose operands all have a known kind first, then those that involve fewer lanes and fewer nodes."]
    for title, ps in groups:
        w += [f"# {title}: {len(ps)}"] + [f"{p}\t{lane(p)}" for p in sorted(ps, key=lambda p: (F[p].unsure > 0, len({l for l, _ in F[p].lines}), len(F[p].lines), p))]
    return "\n".join(w) + "\n", {t: len(ps) for t, ps in groups}


def main(native, out, *pins):
    native = pathlib.Path(native).resolve(); sys.setrecursionlimit(5000)
    S = Sources(native, [p.split("=", 1) for p in pins]); G = Grammar(S); R = Registry(S); R.binary = set(G.prec)
    here = pathlib.Path(__file__).resolve().parent
    root = native / "upstream/gobra-d2c5af5/src/test/resources/regressions"
    rows = json.loads((here / "blockers.json").read_text())["rows"]
    kept = {x["upstream_path"].split("/regressions/")[1] for x in json.loads((here.parents[1] / "parity-packages/divergences/manifest.json").read_text())["cases"]}
    C, w, res, used = collections.Counter, [], {}, set()
    code = lambda ks: ", ".join(f"`{k}`" for k in ks)
    def table(head, body):
        w.extend(["", "| " + " | ".join(head) + " |", "|" + "---|" * len(head)] + ["| " + " | ".join(str(x).replace("|", "\\|") for x in b) + " |" for b in body] + [""])
    for r in rows:
        sites = {(x["line"], x["error"]) for x in r["sites"]}
        try: f = Loader(R, G, root / r["path"]).check()
        except Stop as e:
            if e.line is None or "##(" in (root / r["path"]).read_text(): res[r["path"]] = str(e); continue
            f = Verdict({(e.line, "parser_error")}, sites); f.lines = [("frontend", e.line)]
        except Broken as e: f = Verdict(e.issues, sites)
        res[r["path"]] = f; used |= f.used
        if r["path"] in kept: f.GT["a type error that native keeps and upstream does not have (parity-packages/divergences)"] = 1
        if r["expected"] == "parser-error" and isinstance(f, File): f.GT["an expected parse error that the parser does not find"] = 1
    F = {p: f for p, f in res.items() if not isinstance(f, str)}
    want = {r["path"]: r["expected"] for r in rows}; agrees = {r["path"] for r in rows if r["last_native"]["agrees"]}
    verify = [p for p in F if want[p] in ("verified", "verification-failure")]
    typed = {p for p, f in F.items() if not f.T and not f.GT}
    ready = {p for p in typed if want[p] in ("type-error", "parser-error") or p in verify and not F[p].L and not F[p].GL}

    was, commit = before(out); gained, lost = ready - was, was - ready
    w += ["# Registry keys that the upstream files need", "",
          f"**Files without a known obstacle: {len(ready)}, before {len(was)}** (`{commit}`): {len(gained)} gained, {len(lost)} lost" + (": " + code(sorted(lost)) if lost else "") + ".", "", "Generated by `keys.py`; do not edit. **This is a prediction read from the sources, not a",
          "result.** Nothing was compiled or run. A file without a missing key has no known",
          "obstacle; whether native then gives the right verdict is a different question.", "", f"Read from `{S.branch}` at `{next(iter(S.read.values()))}`, all lanes." if S.branch else "Read from the commits of the lanes: " + ", ".join(f"{l} `{h}`" for l, h in S.read.items()) + ".",
          "The prefix of a file `raw_PREFIX_*.go` says whose it is.", "", "## Keys registered twice", ""]
    seen = collections.defaultdict(list)
    for what, lane, field, key, at in R.rows: seen[what, field, key].append((lane, at))
    twice = {k: v for k, v in seen.items() if len(v) > 1}
    w += [f"- {what} {field} `{key}`: " + ", ".join(f"{l} ({at})" for l, at in v) for (what, field, key), v in sorted(twice.items())] or ["None. `feAddTyping` and `feMerge` would panic at start on one."]
    w += ["", f"{len(seen)} keys are registered: " + ", ".join(f"{l} {n}" for l, n in sorted(C(l for _, l, _, _, _ in R.rows).items())) + "."]
    dead = sorted(k for w_, f_, k in seen if w_ == "typing" and f_ == "Exprs" and k in CORE_FORMS)
    if dead: w += ["", "Typing handlers that never run, because the core types these itself first: " + code(dead) + "."]
    idle = sorted({k for (_, field, k) in seen if field in ("Types", "Exprs", "Values") and k not in used})
    w += ["", "Registered, but needed by no upstream file: " + (code(idle) or "none") + "."]

    if R.gone: w += ["", "Refusals that `keys.py` knew and that are no longer in the source, so not counted: " + "; ".join(R.gone) + "."]
    w += ["", "## How to read this", "",
          "- `keys.py` ports the lexer, the parser and the walk of `lane/frontend`, and gives operands a kind",
          "  (`pointer`, `seq`, ..) as `kindOf` does. A key is found as `stem:kind`, then as `stem`.",
          "- Facts that it states by itself are tied to a piece of source text. It stops, or lists the refusal as",
          "  gone, when the text changes. A registration that it cannot read stops it too.",
          "- A handler may still refuse a case. Only a few such refusals are modelled: those of `len`, `cap`,",
          "  `*` and `&`, of memory cells, and of calls. So the candidates below are an upper bound.",
          "- Not seen: what the ghost pass refuses, the values that a lane cannot compare or store, which",
          "  proofs a conversion to an interface asks for, and whether the solver answers.",
          "- Imports are read as `raw_flow_packages.go` does, with the `-I` of the file only, as the survey runs it.",
          "  What an imported package lacks counts for the file.",
          "- 86 files were compared with their rows by hand, see README.md."]
    w += ["", "## Files that need nothing more", "", "The first candidates for a verdict: **a prediction, not a result.**"]
    table(["expected", "files", "read by the parser", "typing complete", "nothing more needed", "of these new"],
          [[k, sum(e == k for e in want.values()), sum(want[p] == k for p in F), sum(want[p] == k for p in typed), sum(want[p] == k for p in ready), sum(want[p] == k and p not in agrees for p in ready)]
           for k in ("verified", "verification-failure", "type-error", "parser-error")])
    w += ["*New* are those that did not agree in the survey at `3be3e69`. ? marks a file with an operand",
          "whose kind was not inferred, so a key with a kind may be missing there.", ""]
    for k in ("verified", "verification-failure", "type-error", "parser-error"):
        w += [f"**{k}**: " + (", ".join(f"`{p}`" + ("?" if F[p].unsure else "") for p in sorted(ready) if want[p] == k) or "none") + ".", ""]

    def by_key(title, text, files, get, others, lowering):
        need = C(k for p in files for k in get(F[p])); only = collections.defaultdict(list)
        for p in files:
            if len(get(F[p])) == 1 and not others(p): only[next(iter(get(F[p])))].append(p)
        w.extend(["## " + title, ""] + text)
        head = ["key", "lane", "files", "only this"] + ([] if lowering else ["of these type errors"])
        table(head, [[f"`{k}`", owner(k, lowering), n, len(only[k]) or ""] + ([] if lowering else [sum(want[p] == "type-error" for p in only[k]) or ""]) for k, n in sorted(need.items(), key=lambda x: (-len(only[x[0]]), -x[1], x[0]))])
        return need
    by_key("Missing typing keys", ["For every file that the parser reads. *Only this*: with the key, the typing of the file is", "complete. For a file with a type error that is all a verdict needs."],
           list(F), lambda f: f.T, lambda p: F[p].GT, False)
    by_key("Missing lowering keys", [f"For the {len(verify)} files to verify. The word before the key is the table of `feLowering`. *Only", "this*: the typing is complete, and with the key the lowering is too."],
           verify, lambda f: f.L, lambda p: F[p].T or F[p].GT or F[p].GL, True)
    w += ["A lane is the one that `CONTRACT.md` gives the construct to. \\* marks a construct that no", "document gives to anyone; the lane is then a proposal.", ""]

    w += ["## What refuses a file without a key", "", "Refusals written into the checker, the loader and the executor. No registration removes them.", "An id is `r` and four signs of the digest of the refusal's text, so that it stays the same from one run to", "the next: a row that leaves the table, or a new one, moves no other. (Before, ids were counted in the order of", "this table, so every row after a change had another number.)"]
    ids, n = {}, C(g for p, f in F.items() for g in [*f.GT, *(f.GL if p in verify else [])])
    for g in sorted(n): ids[g] = "r" + hashlib.blake2b(g.encode(), digest_size=2).hexdigest()   # stable whatever the order of the rows
    assert len(set(ids.values())) == len(ids), "two refusals with one id"
    alone = C(next(iter(x)) for x in ([*F[p].GT, *(F[p].GL if p in verify else [])] for p in F if not F[p].T and not (p in verify and F[p].L)) if len(set(x)) == 1)
    table(["id", "refusal", "lane", "files", "only this"], [[i, g, gate_owner(g), n[g], alone[g] or ""] for g, i in ids.items()])

    w += ["## Order that completes most files", "", "Greedy over keys and refusals together: each step adds what completes most further files", "per item. It weighs every item the same, so it shows where files are, not effort."]
    def all_of(p): f = F[p]; return frozenset([("typing", k) for k in f.T] + [("refusal", g) for g in f.GT] + ([] if p not in verify else [("lowering", k) for k in f.L] + [("refusal", g) for g in f.GL]))
    left, done, total, steps = [(p, all_of(p)) for p in F if p not in ready], set(), len(ready), []
    while left and len(steps) < 30:
        cand = C(x - done for _, x in left); best = None
        for m in sorted(cand, key=lambda m: (len(m), sorted(m))):
            if len(m) > 14: break
            gain = sum(v for x, v in cand.items() if x <= m)
            if best is None or gain / len(m) > best[0]: best = gain / len(m), m
        if best is None: break
        m = best[1]; done |= m; got = [p for p, x in left if x <= done]; left = [(p, x) for p, x in left if not x <= done]; total += len(got)
        steps.append([len(steps) + 1, "; ".join(f"{t} `{k}`" if t != "refusal" else f"{ids[k]} {k}" for t, k in sorted(m)), len(got), sum(want[p] == "type-error" for p in got), total])
    table(["step", "add", "files", "type errors", "total"], steps)

    bad = sorted((p, e) for p, e in res.items() if isinstance(e, str))
    w += ["## Files that the parser refuses", "", "By a port of `raw_fe_parse.go`. A refusal gives no verdict. A syntax error that it is sure", "of is one: those files are not here."]
    table(["file", "expected", "why"], [[f"`{p}`", want[p], e.replace("\n", "end of line")] for p, e in bad])
    w += ["## Every file", "", "Missing keys for typing and for lowering, and the refusals by id. Lowering is empty for a file", "that expects an error of the parser or the checker."]
    def row(r):
        f = F.get(r["path"])
        if f is None: return [f"`{r['path']}`", r["expected"], "not read by the parser", "", ""]
        low = r["path"] in verify
        return [f"`{r['path']}`" + ("?" if f.unsure else ""), r["expected"], code(f.T) or "-", (code(f.L) or "-") if low else "", " ".join(ids[g] for g in [*f.GT, *(f.GL if low else [])])]
    table(["file", "expected", "typing", "lowering", "refusals"], [row(r) for r in rows])
    pathlib.Path(out).write_text("\n".join(w).replace("\n\n\n", "\n\n").rstrip() + "\n")
    text, counts = first_run(F, ready, rows, f"{S.branch} {next(iter(S.read.values()))}" if S.branch else "the lane heads that KEYS.md names"); pathlib.Path(out).with_name("FIRST_RUN.txt").write_text(text)
    print(f"without a known obstacle {len(ready)}, before {len(was)}: {len(gained)} gained, {len(lost)} lost;", counts)
    print("read", len(F), "typing complete", len(typed), "nothing more needed", dict(C(want[p] for p in ready)), "registered twice", len(twice))
    return F, R, want, verify, ready


if __name__ == "__main__":
    if len(sys.argv) < 3 or not all("=" in p for p in sys.argv[3:]): raise SystemExit(__doc__)
    main(*sys.argv[1:])
