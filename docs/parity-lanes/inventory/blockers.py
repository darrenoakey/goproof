"""Derive blockers.json: what keeps each upstream regression file from a native verdict.

Read only, except for the one output file. Standard library only.

  python3 -I blockers.py REPO UPSTREAM SURVEY_JSON OUT_JSON

REPO is this worktree, UPSTREAM the Gobra checkout, SURVEY_JSON the last survey.
Constructs are found on tokens; comments and string contents never count. Each
refusal is cited by a pattern that is looked up in the native source on every
run: if the source changes so that a citation no longer matches, the run fails.
"""
import collections, hashlib, itertools, json, math, pathlib, re, sys

LANES = ["frontend", "heap", "abstraction", "collections", "solver", "integrator"]
F, CMD = "internal/nativegobra/front/", "cmd/goproof-native/"

# Where the measured route, `goproof-native package`, refuses. name -> file, pattern
SITES = {
    "token": (F + "raw_package.go", r'token %s is outside the package fragment'),
    "tokens": (F + "raw_jump.go", r'^var jumpTokens'),
    "word": (F + "raw.go", r'^func gobraIdentifier'),
    "lexer": (F + "raw.go", r'lexErr = unsupported\('),
    "comment": (F + "raw.go", r'unsupported comment or directive in raw Gobra'),
    "signature": (F + "raw_jump.go", r'parameters and results must be named int or bool values'),
    "body": (F + "raw_package.go", r'the package fragment has ordinary functions with a body'),
    "statement": (F + "raw_jump.go", r'refuse := func\(\) error'),
    "expression": (F + "raw_jump.go", r'return "", fmt.Errorf\("unsupported expression'),
    "conversion": (F + "raw_package_check.go", r'a call of the predeclared %s, a conversion or builtin'),
    "results": (F + "raw_package_check.go", r'a call of a function with several results'),
    "constvalue": (F + "raw_package.go", r'a constant has one value'),
    "consttype": (F + "raw_package.go", r'a constant is int or bool'),
    "implies": (F + "raw_jump.go", r'==> is supported only at the top of a clause'),
    "clausetext": (F + "raw_jump.go", r'unsupported\(t.pos, "%s: %v", t.lit, err\)'),
    "constname": (F + "raw_package_check.go", r'k.bad = true // of a type or form the lane does not model'),
    "oneline": (F + "raw_jump.go", r'must be on one line'),
    "measure": (F + "raw_jump.go", r'only one bare decreases is supported on a function'),
    "loopmeasure": (F + "raw_jump.go", r'a loop can have one measure of one int'),
    "linear": (F + "raw_jump_exec.go", r'only linear arithmetic and division by a nonzero constant'),
    "nofunction": (F + "raw_package_exec.go", r'has no function to prove'),
    "clause": (F + "raw_package.go", r'the file does not start with a package clause'),
    "importpath": (F + "raw_package.go", r'import path %s is outside the package fragment'),
    "importmissing": (F + "raw_package.go", r'no package below the include directories'),
    "importerror": (F + "raw_package.go", r'package %s has type errors'),
    "importclause": (F + "raw_package.go", r'the other files declare'),
    "importcycle": (F + "raw_package.go", r'import cycle'),
    "recursion": ("internal/nativegobra/front/calls.go", r'recursive scalar call dependency'),
    "option": (CMD + "package.go", r'asks for the unsupported option'),
}

# construct -> lane, refusal sites, raw lanes that read a restricted form of it.
# A raw lane is reached by `goproof-native raw`, not by the package command.
C = {}
def add(lane, sites, names, raw=()):
    for n in names.split():
        C[n] = {"lane": lane, "sites": sites.split(), "raw_lanes": [F + x for x in raw]}

add("frontend", "token word", "pure", ["raw_pure.go", "raw_perm.go", "raw_ghost.go"])
add("frontend", "token word", "old", ["raw_fieldperm.go", "raw_slice_eval.go", "raw_ghost_loop.go"])
add("frontend", "token word", "ghost", ["raw_ghost.go", "raw_ghost_loop.go", "raw_perm.go"])
add("frontend", "token word", "integer-type", ["raw_ghost.go"])
add("frontend", "token word", "assume inhale exhale refute assert-by preserves let asserting before trusted opaque reveal "
    "blank-identifier closure-spec match adt domain iota type-expression")
add("frontend", "token tokens", "ternary", ["raw_heap.go"])
add("frontend", "token tokens", "bitwise", ["raw_const.go", "raw_opaque.go"])
add("frontend", "token tokens", "struct-type", ["raw_record.go", "raw_fieldperm.go"])
add("frontend", "token tokens", "named-type float-literal rune-literal variadic")
add("frontend", "expression", "string-literal other-integer-literal func-literal")
add("frontend", "signature", "string-type float-type error-type func-type unnamed-parameter-or-result")
add("frontend", "signature", "sized-integer", ["raw.go"])
add("frontend", "conversion", "integer-conversion")
add("frontend", "consttype", "other-typed-constant")
add("frontend", "constvalue", "multi-value-constant")
add("frontend", "body", "method", ["raw_record.go", "raw_perm.go"])
add("frontend", "body", "bodyless-function", ["raw_pure.go"])
add("frontend", "implies", "nested-implication")
add("frontend", "oneline", "multiline-clause")
add("frontend", "measure", "function-measure")
add("frontend", "loopmeasure", "loop-measure-form")
add("frontend", "comment", "annotation-comment")
add("frontend", "clausetext", "ghost-equality")

add("heap", "token word", "acc", ["raw_heap.go", "raw_fieldperm.go", "raw_perm.go", "raw_slice_exec.go"])
add("heap", "token word", "permission-amount", ["raw_perm.go"])
add("heap", "token word", "len-cap", ["raw_slice_eval.go", "raw_array_local.go"])
add("heap", "token word", "nil", ["raw_perm.go"])
add("heap", "token word", "new make ghost-pointer")
add("heap", "token tokens", "shared-variable", ["raw_array_local.go", "raw_slice.go"])
add("heap", "token tokens", "address-of", ["raw_fieldperm.go"])
add("heap", "token tokens", "array-type", ["raw_array.go", "raw_array_local.go"])
add("heap", "token tokens", "slice-type slice-expression", ["raw_slice.go"])
add("heap", "token tokens", "index", ["raw_slice_eval.go", "raw_array_math.go"])
add("heap", "signature expression", "pointer", ["raw_heap.go", "raw_perm.go"])
add("heap", "conversion", "append copy")
add("heap", "token tokens", "map-type")

add("abstraction", "token word", "predicate fold unfold unfolding implements typeOf isComparable atomic critical-region")
add("abstraction", "token tokens", "interface type-assertion channel go-statement magic-wand")
add("abstraction", "importmissing", "sync-package")

add("collections", "token word", "sequence set multiset dictionary option set-operation elem")
add("collections", "token word", "collection-len")
add("collections", "token tokens", "collection-index collection-slice collection-domain-range collection-interval collection-update")
add("collections", "statement", "sequence-concatenation")
add("collections", "lexer", "multiplicity")

add("solver", "token word", "forall", ["raw_array_init.go", "raw_record_quantifier.go", "raw_slice.go"])
add("solver", "token word", "exists", ["raw_array_search.go"])
add("solver", "linear", "nonlinear-arithmetic")

add("integrator", "option", "option-hyper option-overflow option-backend option-friend option-other")
add("integrator", "token word", "hyperproperty package-invariant outline")
add("integrator", "token tokens", "defer", ["raw.go"])
add("integrator", "token tokens", "switch range-loop global-variable assign-such-that other-assignment-operator")
add("integrator", "statement", "early-return multi-assignment if-initializer multi-variable-declaration")
add("integrator", "results", "multi-result-call")
add("integrator", "recursion", "recursion")
add("integrator", "constname", "undefined-name-in-constant")
add("integrator", "importpath", "import-path-form")
add("integrator", "importmissing", "import-not-found")
add("integrator", "importerror importclause", "error-in-import")
add("integrator", "importcycle", "import-cycle")
add("integrator", "nofunction", "package-without-function")
add("integrator", "clause", "malformed-package-clause")

# Read by the package route. They are listed in a row, never as a blocker.
SUPPORTED = ("import constant function requires ensures assert loop-invariant loop-measure bare-decreases "
             "if for label break continue return variable assignment call call-statement implication").split()

# Files that 3be3e69 called proved although it had refused these functions. Every
# function of the other files with exit 0 was lowered: README.md, "Unearned".
UNEARNED = {"features/no_semicolons/examples/tour/Test1.gobra": ["max", "sort", "client1"]}

TOK = re.compile(r'''(?P<ws>[ \t\r]+)|(?P<nl>\n)|(?P<com>//[^\n]*|/\*.*?\*/)|(?P<raw>`[^`]*`)|(?P<str>"(?:\\.|[^"\\\n])*")
 |(?P<rune>'(?:\\[^\n][0-9a-fA-F]*|[^'\\\n])')
 |(?P<float>\d[\d_]*\.(?!\.)(?:\d[\d_]*)?(?:[eE][+-]?\d+)?i?|\d[\d_]*[eE][+-]?\d+i?|\.\d[\d_]*(?:[eE][+-]?\d+)?i?)
 |(?P<int>0[xX][0-9a-fA-F_]+|0[bB][\d_]+|0[oO][\d_]+|\d[\d_]*)|(?P<id>[^\W\d]\w*)
 |(?P<op>==>|--\*|<<=|>>=|&\^=|\.\.\.|\.\.|&&|\|\||<-|\+\+|--|===|!==|==|!=|<=|>=|:=|:\||::|\+=|-=|\*=|/=|%=|&=|\|=|\^=|<<|>>|&\^|.)''', re.S | re.X)
Tok = collections.namedtuple("Tok", "kind text line col auto")
SCALARS = {"int", "bool"}
SIZED = {"int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr", "byte", "rune"}
WORDS = {  # reserved in Gobra, so an identifier token is the construct
    "pure": "pure", "old": "old", "ghost": "ghost", "integer": "integer-type", "assume": "assume", "inhale": "inhale",
    "exhale": "exhale", "refute": "refute", "by": "assert-by", "contra": "assert-by", "preserves": "preserves", "let": "let",
    "asserting": "asserting", "before": "before", "trusted": "trusted", "opaque": "opaque", "reveal": "reveal", "_": "blank-identifier",
    "as": "closure-spec", "proof": "closure-spec", "match": "match", "adt": "adt", "axiom": "domain", "iota": "iota",
    "acc": "acc", "perm": "permission-amount", "writePerm": "permission-amount", "noPerm": "permission-amount",
    "len": "len-cap", "cap": "len-cap", "nil": "nil", "new": "new", "make": "make", "gpointer": "ghost-pointer",
    "share": "shared-variable", "pred": "predicate", "fold": "fold", "unfold": "unfold", "unfolding": "unfolding",
    "implements": "implements", "typeOf": "typeOf", "isComparable": "isComparable", "atomic": "atomic", "critical": "critical-region",
    "opensInvariants": "critical-region", "interface": "interface", "chan": "channel", "go": "go-statement", "select": "channel",
    "apply": "magic-wand", "seq": "sequence", "set": "set", "mset": "multiset", "dict": "dictionary", "option": "option", "some": "option",
    "none": "option", "get": "option", "union": "set-operation", "intersection": "set-operation", "setminus": "set-operation",
    "subset": "set-operation", "elem": "elem", "forall": "forall", "exists": "exists", "low": "hyperproperty", "lowContext": "hyperproperty",
    "rel": "hyperproperty", "pkgInvariant": "package-invariant", "openDupPkgInv": "package-invariant", "dup": "package-invariant",
    "importRequires": "package-invariant", "mayInit": "package-invariant", "friendPkg": "package-invariant", "outline": "outline",
    "defer": "defer", "switch": "switch", "goto": "goto-or-fallthrough", "fallthrough": "goto-or-fallthrough", "struct": "struct-type",
    "map": "map-type",
}
OPS = {"@": "shared-variable", "?": "ternary", "#": "multiplicity", "--*": "magic-wand", "<-": "channel", ":|": "assign-such-that",
       "..": "collection-interval", "|": "bitwise", "^": "bitwise", "<<": "bitwise", ">>": "bitwise", "&^": "bitwise",
       "*=": "other-assignment-operator", "/=": "other-assignment-operator", "%=": "other-assignment-operator", "&=": "other-assignment-operator",
       "|=": "other-assignment-operator", "^=": "other-assignment-operator", "<<=": "other-assignment-operator", ">>=": "other-assignment-operator",
       "&^=": "other-assignment-operator", "===": "ghost-equality", "!==": "ghost-equality"}
CLAUSES = {"requires", "ensures", "preserves", "invariant", "decreases", "assert"}
OPTIONS = {"--hyperMode": "option-hyper", "--enableExperimentalHyperFeatures": "option-hyper", "--overflow": "option-overflow", "--int32": "option-overflow",
           "--backend": "option-backend", "--experimentalFriendClauses": "option-friend"}


def lex(src):
    """Tokens with Go's automatic semicolons, and the comments."""
    out, comments, line, start = [], [], 1, 0
    def newline(col):
        if out and (out[-1].kind in ("id", "int", "float", "rune", "str", "raw") and out[-1].text not in KEYWORDS_NO_SEMI
                    or out[-1].text in (")", "]", "}", "++", "--")):
            out.append(Tok("op", ";", line, col, True))
    for m in TOK.finditer(src):
        k, t, col = m.lastgroup, m.group(), m.start() - start + 1
        if k == "nl": newline(col)
        elif k == "com":
            comments.append((line, t))
            if "\n" in t: newline(col)
        elif k != "ws": out.append(Tok(k, t, line, col, False))
        if "\n" in t: line += t.count("\n"); start = m.start() + t.rindex("\n") + 1
    newline(1)
    return out, comments
KEYWORDS_NO_SEMI = set("package import const type func var if else for range switch select case default go defer goto chan map struct interface".split())


def partners(T):
    """Index of the closing bracket of each opening one, and the reverse."""
    pair, open_ = {}, []
    for i, t in enumerate(T):
        if t.kind == "op" and t.text in "([{": open_.append(i)
        elif t.kind == "op" and t.text in ")]}" and open_:
            j = open_.pop(); pair[i], pair[j] = j, i
    return pair


def split(T, a, b, sep=","):
    """T[a:b] at top-level separators."""
    out, depth, cur = [], 0, []
    for t in T[a:b]:
        if t.kind == "op" and t.text in "([{": depth += 1
        elif t.kind == "op" and t.text in ")]}": depth -= 1
        if depth == 0 and t.text == sep: out.append(cur); cur = []
        else: cur.append(t)
    return [x for x in out + [cur] if x]


def options(src):
    """The options in a file as package.go reads them, on raw text: `##(..)`."""
    out = []
    for m in re.finditer(r"##\((.*)\)", src):
        w, i = m[1].split(), 0
        while i < len(w):
            line = src.count("\n", 0, m.start()) + 1
            if w[i] == "-I" and i + 1 < len(w): out.append(("-I", w[i + 1], line)); i += 2; continue
            out.append((w[i], "", line)); i += 1
    return out


class Scan:
    """The constructs of one file, each with the lines it is on."""
    def __init__(self, src):
        self.found = collections.defaultdict(list)
        self.T, self.comments = lex(src)
        self.pair = partners(self.T)
        self.imports, self.funcs, self.types = [], {}, set()
        self.options = options(src)
        self.run()

    def hit(self, name, t):
        line = t if isinstance(t, int) else t.line
        if line not in self.found[name]: self.found[name].append(line)

    def tok(self, i): return self.T[i] if 0 <= i < len(self.T) else Tok("eof", "", 0, 0, False)

    def close(self, i): return self.pair.get(i, len(self.T))

    def is_value_end(self, i):
        """T[i] can end an operand, so what follows is binary or an index."""
        t = self.tok(i)
        if t.auto or t.kind == "eof": return False
        if t.kind in ("int", "float", "str", "raw", "rune"): return True
        if t.kind == "id": return t.text not in KEYWORDS_NO_SEMI | CLAUSES | {"return", "assume", "inhale", "exhale", "refute", "fold", "unfold", "unfolding", "in", "union", "intersection", "setminus", "elem", "subset", "implements", "let", "asserting", "apply", "ghost", "pure", "gpointer"}
        return t.text in (")", "]", "}")

    def run(self):
        T, tok = self.T, self.tok
        for line, c in self.comments:
            body = c[2:].lstrip()
            if body.startswith("@") or c.startswith(("//line ", "/*line ", "//go:")): self.hit("annotation-comment", line)
        head = [t.text for t in T[:2]]
        if head[:1] != ["package"] or len(T) < 2 or T[1].kind != "id": self.hit("malformed-package-clause", T[0] if T else 1)
        for i, t in enumerate(T):
            if t.kind == "id" and t.text == "type" and tok(i + 1).kind == "id": self.types.add(tok(i + 1).text)
        depth, top = 0, []            # top: indices at brace and paren depth 0
        self.kindof = {}              # index of `{` or `(` -> what it opens
        for i, t in enumerate(T):
            if t.kind == "op" and t.text in ")]}": depth -= 1
            if depth == 0: top.append(i)
            if t.kind == "op" and t.text in "([{": depth += 1
            self.token(i, t)
        self.top(top)
        self.clauses()
        # len, xs[i] and xs[i:j] of a collection, when the file has nothing else they could apply to
        if set(self.found) & {"sequence", "set", "multiset", "dictionary"} and not set(self.found) & {"slice-type", "array-type", "map-type", "string-type", "string-literal", "variadic", "channel", "adt", "import"}:
            for a, b in (("len-cap", "collection-len"), ("index", "collection-index"), ("slice-expression", "collection-slice")):
                if a in self.found: self.found[b] = self.found.pop(a)

    # ---- constructs that single tokens and their neighbours show
    def token(self, i, t):
        T, tok, hit = self.T, self.tok, self.hit
        p, n = tok(i - 1), tok(i + 1)
        if t.kind == "float": hit("float-literal", t)
        elif t.kind == "rune": hit("rune-literal", t)
        elif t.kind in ("str", "raw"): self.kindof[i] = "str"
        elif t.kind == "int":
            if not re.fullmatch(r"0|[1-9]\d{0,8}", t.text): hit("other-integer-literal", t)
        elif t.kind == "id":
            w = t.text
            if w in WORDS:
                if w == "opaque" or w != "package": hit(WORDS[w], t)
            elif w == "domain": hit("domain" if n.text == "{" else "collection-domain-range", t)
            elif w == "range":
                hit("collection-domain-range" if n.text == "(" and p.text not in (":=", "=") else "range-loop", t)
            elif w == "package" and i > 0 and tok(i - 1).text != "" and self.inside(i): hit("magic-wand", t)
            elif w == "type" and n.text == "[": hit("type-expression", t)
            elif w in SIZED and p.text != ".":
                hit("integer-conversion" if n.text == "(" else "sized-integer", t)
            elif w == "int" and n.text == "(" and p.text != "func": hit("integer-conversion", t)
            elif w in ("float32", "float64", "complex64", "complex128") and p.text != ".": hit("float-type", t)
            elif w == "string" and p.text != ".": hit("string-type", t)
            elif w == "error" and p.text != "." and n.text not in (":=", "="): hit("error-type", t)
            elif w == "any": hit("interface", t)
            elif w in ("append", "copy") and n.text == "(" and p.text not in (".", "func"): hit(w, t)
            elif w == "close" and n.text == "(" and p.text not in (".", "func"): hit("channel", t)
            elif w == "delete" and n.text == "(" and p.text not in (".", "func"): hit("map-type", t)
            elif w == "func" and self.inside(i) and self.opener(i) != "domain": hit("func-literal" if self.literal(i) else "func-type", t)
        elif t.text == "?" and (p.text in ("case", ",", "{", "(") or p.text == ":" and self.opener(i) == "match"): hit("match", t)
        elif t.text in OPS: hit(OPS[t.text], t)
        elif t.text == "...":
            hit("array-type" if p.text == "[" else "variadic", t)
        elif t.text == "++" and (n.kind == "id" and not n.auto or n.text in ("(",)) and n.line == t.line: hit("sequence-concatenation", t)
        elif t.text == "++" and not n.auto and n.text not in (";", "}", "{", ")") : hit("sequence-concatenation", t)
        elif t.text == "&":
            hit("bitwise" if self.is_value_end(i - 1) else "address-of", t)
        elif t.text == "*":
            if self.is_value_end(i - 1) and not self.type_position(i): self.product(i)
            else: hit("pointer", t)
        elif t.text == "(" and p.text == "acc" and len(split(T, i + 1, self.close(i))) > 1: hit("permission-amount", t)
        elif t.text == "." and n.text == "(": hit("type-assertion", t)
        elif t.text == "[": self.bracket(i, t)
        elif t.text == "=" and self.enclosing(i) == "[": hit("collection-update", t)

    def inside(self, i):
        """Whether T[i] is inside some bracket or not first of a member."""
        return self.enclosing(i) is not None or not (i == 0 or self.tok(i - 1).text in (";", "ghost", "pure", "atomic", "trusted", "opaque"))

    def enclosing(self, i):
        j = i - 1
        while j >= 0:
            t = self.T[j]
            if t.kind == "op" and t.text in ")]}": j = self.pair.get(j, 0)
            elif t.kind == "op" and t.text in "([{": return t.text
            j -= 1
        return None

    def opener(self, i):
        """`domain`, `match` or `match-expression` when that is what the brace around T[i] belongs to."""
        j = i - 1
        while j >= 0:
            t = self.T[j]
            if t.kind == "op" and t.text in ")]}": j = self.pair.get(j, 0)
            elif t.kind == "op" and t.text in "([{": break
            j -= 1
        if j < 1 or self.T[j].text != "{": return ""
        if self.T[j - 1].text == "domain": return "domain"
        k = j - 1
        while k >= 0 and not (self.T[k].kind == "op" and self.T[k].text in "{};"):
            if self.T[k].text == "match": return "match" if k == 0 or self.tok(k - 1).text in (";", "{", "}") else "match-expression"
            k = self.pair.get(k, k) if self.T[k].text in (")", "]") else k
            k -= 1
        return ""

    def literal(self, i):
        j = i + 1
        if self.tok(j).kind == "id": j += 1
        if self.tok(j).text != "(": return False
        j = self.close(j) + 1
        while j < len(self.T) and not self.T[j].auto and self.T[j].text not in ("{", ",", ")", "}", "=", ";", "]"):
            if self.T[j].text == "(": j = self.close(j)
            j += 1
        return self.tok(j).text == "{"

    def type_position(self, i):
        """`x *T` in a declaration or signature, not a product."""
        n, p = self.tok(i + 1), self.tok(i - 1)
        if p.kind != "id" and p.text not in (")", "]"): return False
        if n.kind == "id" and (n.text in self.types or n.text in SCALARS | SIZED | {"string", "error", "any"}): return True
        if n.text in ("[", "*", "struct", "interface", "map", "chan", "func", "seq", "set", "mset", "dict", "option"): return True
        # qualifier.Type in a declaration
        return n.kind == "id" and self.tok(i + 2).text == "." and self.tok(i - 2).text in ("var", "(", ",") and n.text in self.qualifiers()

    def qualifiers(self):
        """What can stand before a dot as a package: the last part of an import path, or its alias."""
        T, out = self.T, set()
        for k, t in enumerate(T):
            if t.kind == "str" and (self.tok(k - 1).text in ("import", "(", ";") or self.tok(k - 1).kind == "id"):
                out.add(t.text.strip('"').split("/")[-1])
                if self.tok(k - 1).kind == "id": out.add(self.tok(k - 1).text)
        return out

    def product(self, i):
        a, b = self.tok(i - 1), self.tok(i + 1)
        if b.text == "-": b = self.tok(i + 2)
        if a.kind == "int" or b.kind == "int" or a.kind == "float" or b.kind == "float": return
        if a.kind == "id" and a.text in self.constants() or b.kind == "id" and b.text in self.constants(): return
        self.hit("nonlinear-arithmetic", self.T[i])

    def constants(self):
        if not hasattr(self, "_consts"):
            self._consts, T = set(), self.T
            for i, t in enumerate(T):
                if t.kind == "id" and t.text == "const":
                    if self.tok(i + 1).text == "(":
                        for part in split(T, i + 2, self.close(i + 1), ";"): self._consts.add(part[0].text)
                    else: self._consts.add(self.tok(i + 1).text)
        return self._consts

    def declared(self):
        """Names of package members, or everything when an unqualified import may add names."""
        T = self.T
        if any(t.text == "import" and self.tok(i + 1).text == "." for i, t in enumerate(T)): return {t.text for t in T}
        return self.constants() | {self.tok(i + 1).text for i, t in enumerate(T) if t.text in ("func", "var", "type", "pred")}

    def bracket(self, i, t):
        hit, p, end = self.hit, self.tok(i - 1), self.close(i)
        inner = self.T[i + 1:end]
        after = self.tok(end + 1)
        if p.kind == "id" and p.text in ("seq", "set", "mset", "dict", "option", "none", "map", "gpointer", "type"): return
        if p.kind == "id" and p.text == "old": return
        if not inner:
            hit("slice-type", t); return
        if self.is_value_end(i - 1) and not (p.kind == "id" and (after.kind == "id" and not after.auto and after.text not in ("in", "union", "intersection", "setminus", "elem", "subset", "implements", "with")) and p.line == t.line and p.col + len(p.text) < t.col):
            d, colon = 0, False
            for x in inner:
                if x.kind == "op" and x.text in "([{": d += 1
                elif x.kind == "op" and x.text in ")]}": d -= 1
                elif d == 0 and x.text == ":": colon = True
            if self.tok(i - 2).text == "func" or self.tok(i - 2).text == "type" and self.enclosing(i) is None and len(inner) > 1: hit("type-parameters", t)
            elif self.tok(i - 2).text == "type": hit("array-type", t)
            elif any(x.text == "=" for x in inner): pass  # a sequence update, seen at its =
            else: hit("slice-expression" if colon else "index", t)
        elif inner[0].text != "...": hit("array-type", t)

    # ---- declarations
    def top(self, top):
        T, tok, hit = self.T, self.tok, self.hit
        for i in top:
            t = T[i]
            if t.kind != "id" or self.enclosing(i) is not None: continue
            first = i == 0 or tok(i - 1).text in (";", "ghost", "pure", "atomic", "trusted", "opaque", "decreases")
            if t.text == "import" and first: self.import_(i)
            elif t.text == "const" and first: self.const(i)
            elif t.text == "var" and first: hit("global-variable", t)
            elif t.text == "func" and first: self.func(i)
        for i, t in enumerate(T):
            if t.kind in ("str", "raw") and i not in self.importtokens(): hit("string-literal", t)
            if t.kind == "id" and t.text == "type":
                parts = [i + 1] if tok(i + 1).kind == "id" else []
                for j in parts:
                    k = j + 2 if tok(j + 1).text == "=" else j + 1
                    if tok(k).text == "ghost": k += 1
                    if tok(k).text not in ("struct", "interface", "adt", "domain"): hit("named-type", t)

    def importtokens(self):
        return self.__dict__.setdefault("_it", set())

    def import_(self, i):
        self.hit("import", self.T[i])
        j = i + 1
        stop = self.close(j) if self.tok(j).text == "(" else next((k for k in range(j, len(self.T)) if self.T[k].text == ";"), len(self.T))
        for k in range(j, min(stop, len(self.T))):
            if self.T[k].kind in ("str", "raw"):
                self.importtokens().add(k)
                self.imports.append((self.T[k].text[1:-1], self.T[k].line))

    def const(self, i):
        T, hit = self.T, self.hit
        hit("constant", T[i])
        j = i + 1
        if self.tok(j).text == "(": specs = split(T, j + 1, self.close(j), ";")
        else:
            stop = next((k for k in range(j, len(T)) if T[k].text == ";"), len(T))
            specs = [T[j:stop]]
        for s in specs:
            names = split(s, 0, next((k for k, x in enumerate(s) if x.text == "="), len(s)))
            if len(names) > 1: hit("multi-value-constant", s[0])
            left = names[-1] if names else []
            eq = next((k for k, x in enumerate(s) if x.text == "="), len(s))
            for k, x in enumerate(s[eq + 1:], eq + 1):
                if x.kind == "id" and x.text not in {"true", "false"} | set(WORDS) | SIZED | {"int", "string", "bool"} and s[k - 1].text != "." and (k + 1 == len(s) or s[k + 1].text not in (".", "(")) and x.text not in self.declared():
                    hit("undefined-name-in-constant", x)
            if len(left) > 1 and left[1].text not in SCALARS: hit("other-typed-constant", s[0])

    def func(self, i):
        T, tok, hit = self.T, self.tok, self.hit
        j, method = i + 1, False
        if tok(j).text == "(":
            method = True; hit("method", T[i]); j = self.close(j) + 1
        name = tok(j).text; j += 1
        hit("function", T[i])
        if tok(j).text == "[": j = self.close(j) + 1
        if tok(j).text != "(": return
        end = self.close(j)
        self.fields(j + 1, end, T[i])
        k = end + 1
        results = 0
        if tok(k).text == "(" :
            results = len(self.fields(k + 1, self.close(k), T[i])); k = self.close(k) + 1
        elif tok(k).text not in ("{", ";", ""):
            hit("unnamed-parameter-or-result", T[i]); results = 1
            while k < len(T) and T[k].text not in ("{", ";"):
                if T[k].text in ("struct", "interface", "domain", "adt") and tok(k + 1).text == "{": k = self.close(k + 1)
                k += 1
        if tok(k).text != "{":
            if not (tok(k - 1).text == "}" ): hit("bodyless-function", T[i])
            return
        self.funcs[name] = (k, self.close(k), results, method)
        self.body(k, self.close(k), name if not method else None)

    def fields(self, a, b, at):
        parts = split(self.T, a, b)
        named = any(len(p) > 1 and p[0].kind == "id" and (p[1].kind == "id" or p[1].text in ("*", "[", "@", "(", "...", "<-")) and p[0].text not in ("seq", "set", "mset", "dict", "option", "map", "chan", "gpointer", "func", "pred", "ghost", "domain") or p[0].text == "ghost" and len(p) > 2 for p in parts)
        if parts and not named: self.hit("unnamed-parameter-or-result", at)
        return parts

    # ---- statements
    def body(self, a, b, name):
        T, tok, hit = self.T, self.tok, self.hit
        last = b - 1
        while last > a and T[last].text == ";": last -= 1
        i = a + 1
        begin = True
        while i < b:
            t = T[i]
            if t.kind == "id":
                if t.text in ("if", "for", "break", "continue", "return"): hit(t.text, t)
                if t.text == "if" or t.text == "switch":
                    j, d = i + 1, 0
                    while j < b and not (T[j].text == "{" and d == 0):
                        if T[j].kind == "op" and T[j].text in "([": d += 1
                        elif T[j].kind == "op" and T[j].text in ")]": d -= 1
                        elif T[j].text == ";" and d == 0 and not T[j].auto and t.text == "if": hit("if-initializer", t)
                        j += 1
                if t.text == "return":
                    stop = next((j for j in range(i, b) if T[j].text == ";" and self.enclosing(j) == self.enclosing(i) or T[j].text == "}" and self.pair.get(j, 0) < i), b)
                    rest = [x for x in T[stop:b] if x.text != ";"]
                    if self.depth_from(a, i) != 1 or rest: hit("early-return", t)
                if t.text == "var":
                    hit("variable", t)
                    if tok(i + 2).text == ",": hit("multi-variable-declaration", t)
                if name and t.text == name and tok(i + 1).text == "(" and tok(i - 1).text != ".": hit("recursion", t)
                if begin and tok(i + 1).text == ":" : hit("label", t)
                if begin and t.text not in WORDS and t.text not in KEYWORDS_NO_SEMI | CLAUSES | {"return", "if"}: self.simple(i, b)
                if tok(i + 1).text == "(" and t.text not in WORDS and t.text not in KEYWORDS_NO_SEMI | CLAUSES | {"return"} : hit("call", t)
            elif begin and t.text == "*": self.simple(i, b)
            begin = t.text in (";", "{", "}", ":") and self.enclosing(i + 1) == "{"
            i += 1

    def depth_from(self, a, i):
        d = 0
        for t in self.T[a:i]:
            if t.kind == "op" and t.text in "([{": d += 1
            elif t.kind == "op" and t.text in ")]}": d -= 1
        return d

    def simple(self, i, b):
        """A statement that starts with an operand: assignment, call or ++."""
        T, d, commas, j = self.T, 0, 0, i
        while j < b:
            x = T[j]
            if x.kind == "op" and x.text in "([{": d += 1
            elif x.kind == "op" and x.text in ")]}":
                d -= 1
                if d < 0: break
            elif d == 0 and x.text == ",": commas += 1
            elif d == 0 and x.text == ";": break
            elif d == 0 and x.text in (":=", "=", "+=", "-="):
                self.hit("assignment", x)
                if commas:
                    self.hit("multi-assignment", x)
                    if self.tok(j + 1).text != "range":
                        rhs = split(T, j + 1, next((k for k in range(j, b) if T[k].text == ";" and self.enclosing(k) == self.enclosing(j)), b))
                        if len(rhs) == 1 and rhs[0][-1].text == ")": self.hit("multi-result-call", x)
                return
            j += 1
        if self.opener(i) == "match-expression": return
        if T[j - 1].text == ")" and self.T[self.pair.get(j - 1, 0) - 1].kind == "id": self.hit("call-statement", T[i])

    # ---- specifications
    def clauses(self):
        T, tok, hit = self.T, self.tok, self.hit
        for i, t in enumerate(T):
            if t.kind != "id" or t.text not in CLAUSES: continue
            start = i == 0 or tok(i - 1).text in (";", "{", "}", ":", "(") or tok(i - 1).text in ("ghost", "pure")
            if not start: continue
            name = {"invariant": "loop-invariant", "decreases": "loop-measure" if self.enclosing(i) == "{" else "bare-decreases"}.get(t.text, t.text)
            j, d = i + 1, 0
            while j < len(T):
                x = T[j]
                if x.kind == "op" and x.text in "([{": d += 1
                elif x.kind == "op" and x.text in ")]}":
                    d -= 1
                    if d < 0: break
                elif x.text == ";" and d == 0: break
                elif x.text == "==>":
                    hit("implication", x)
                    if d: hit("nested-implication", x)
                j += 1
            part = T[i + 1:j]
            if any(x.line != t.line for x in part): hit("multiline-clause", t)
            if t.text == "decreases":
                loop = name == "loop-measure" and self.before_loop(j)
                if not loop and part: hit("function-measure", t); continue
                if loop and (len(split(part, 0, len(part))) != 1 or part[0].text == "_" or any(x.text == "if" for x in part)): hit("loop-measure-form", t); continue
                name = "loop-measure" if loop else "bare-decreases"
            hit(name, t)

    def before_loop(self, j):
        """After the clause ending at j, and more clauses, comes `for`."""
        while j < len(self.T):
            t = self.tok(j)
            if t.text == ";": j += 1; continue
            if t.text in CLAUSES:
                while j < len(self.T) and self.T[j].text != ";": j = self.close(j) if self.T[j].text in ("(", "[", "{") else j; j += 1
                continue
            return t.text == "for" or t.kind == "id" and self.tok(j + 1).text == ":"
        return False


def annotated(src):
    """Expected diagnostics, by the rules of docs/parity-lanes/review/COMPARISON.md: each
    belongs to the next line that is neither an annotation nor a line comment; `//@` is code."""
    lines, out, ignore = src.splitlines(), [], False
    for i, l in enumerate(lines):
        if re.fullmatch(r"\s*//::\s*IgnoreFile\(.*\)\s*", l): ignore = True
        if m := re.fullmatch(r"\s*//::\s*ExpectedOutput\((.*)\)\s*", l):
            j = i + 1
            while j < len(lines) and re.match(r"\s*//(?!@)", lines[j]): j += 1
            out.append([j + 1, m[1]])
    return ignore, out


def verdict(notes):
    if not notes: return "verified"
    return {("type_error",): "type-error", ("parser_error",): "parser-error"}.get(tuple(sorted({k for _, k in notes})), "verification-failure")


class Packages:
    """Imports as raw_package.go resolves them, for one file and its include directories."""
    def __init__(self): self.scans = {}

    def scan(self, p):
        if p not in self.scans: self.scans[p] = Scan(p.read_text(encoding="utf-8"))
        return self.scans[p]

    def includes(self, p, s):
        return [(p.parent / d).resolve() for o, d, _ in s.options if o == "-I"]

    def follow(self, p, include, path=()):
        """import path -> files, and failures as construct -> lines, of p and what it imports."""
        s, own, files = self.scan(p), collections.defaultdict(list), {}
        for name, line in s.imports:
            ident = r"[A-Za-z_]\w*"
            if name == "sync" or name.startswith("sync/"): own["sync-package"].append(line)
            if not re.fullmatch(ident + "(/" + ident + ")*", name): own["import-path-form"].append(line); 
            d = next((c for c in (i / name for i in include) if c.is_dir() and any(c.glob("*.gobra"))), None)
            if d is None:
                if name != "sync" and not name.startswith("sync/"): own["import-not-found"].append(line)
                continue
            if d in path: own["import-cycle"].append(line); continue
            texts = [q.read_text(encoding="utf-8") for q in sorted(d.glob("*.gobra"))]
            clauses = {m[1] for t in texts for m in re.finditer(r"(?m)^\s*package\s+(\w+)", t)}
            if len(clauses) > 1 or any(k in ("type_error", "parser_error") for t in texts for _, k in annotated(t)[1]): own["error-in-import"].append(line)
            here = files.setdefault(name, set())
            if any(d.glob("*.go")): own["import-of-go-files"].append(line)
            for q in sorted(d.glob("*.gobra")):
                here.add(q)
                o, f = self.follow(q, include, path + (d,))
                if o: self.scans.setdefault("own", {}).setdefault(q, {}).update(o)
                for v in f.values(): here |= v
        return own, files


def sites(repo):
    out = {}
    for k, (f, pat) in SITES.items():
        for n, l in enumerate((repo / f).read_text().splitlines(), 1):
            if re.search(pat, l): out[k] = f"{f}:{n}"; break
        else: raise SystemExit(f"no line of {f} matches {pat!r}: citation {k} is stale")
    return out


def reserved(repo):
    """The words gobraIdentifier refuses, read from its source, less those a clause starts with."""
    text = (repo / F / "raw.go").read_text()
    body = text[text.index("func gobraIdentifier"):]
    return set(re.findall(r'"([^"]+)"', body[body.index("case "):body.index("return false")])) - {"requires", "ensures", "invariant", "decreases", "assert"}


ADMITTED = set("( ) { } , ; : = := ++ -- += -= + - * / % == != < <= > >= && || ! . ==>".split())


def uncovered(s, words):
    """Tokens the package route refuses on a line where no refused construct was found."""
    lines = {l for k, v in s.found.items() if k in C for l in v}
    for i, t in enumerate(s.T):
        if t.kind == "op": bad = t.text not in ADMITTED
        elif t.kind == "id": bad = t.text in words or t.text in KEYWORDS_NO_SEMI - {"case", "default", "package", "import", "const", "func", "var", "if", "else", "for"}
        else: bad = t.kind != "int" and i not in s.importtokens()
        if bad and t.line not in lines: yield t


def owner(expected, blockers):
    """One lane to start with. README.md states the rule."""
    blockers = set(blockers)
    lanes = {C[b]["lane"] for b in blockers}
    if not blockers: return "integrator"
    if any(b.startswith("option-") or b == "hyperproperty" for b in blockers): return "integrator"
    if lanes == {"integrator"}: return "integrator"
    if expected in ("type-error", "parser-error"): return "frontend"
    if blockers & {"adt", "domain", "closure-spec"}: return "frontend"
    return next(l for l in ("abstraction", "collections", "heap", "solver", "frontend") if l in lanes)


def summary(rows):
    """SUMMARY.md: tables that lanes choose their next files from. Generated, never edited."""
    n, w = collections.Counter, []
    def table(head, body):
        w.extend(["", "| " + " | ".join(head) + " |", "|" + "---|" * len(head)] + ["| " + " | ".join(map(str, b)) + " |" for b in body] + [""])
    code = lambda ks: ", ".join(f"`{k}`" for k in ks)
    w += ["# Upstream files and what blocks them", "", "Generated by `blockers.py`; do not edit. README.md says what the words mean.",
          "Counts are of constructs found in the text. That a file loses its last blocker",
          "does not mean that native then gives the right verdict.", "", "## State by expected verdict"]
    states, kinds = ["agrees", "recheck", "disagrees", "remeasure", "blocked", "unknown"], ["verified", "verification-failure", "type-error", "parser-error"]
    c = n((r["expected"], r["state"]) for r in rows)
    table(["expected"] + states + ["all"], [[k] + [c[k, s] for s in states] + [sum(c[k, s] for s in states)] for k in kinds] + [["all"] + [sum(c[k, s] for k in kinds) for s in states] + [len(rows)]])
    B = [r for r in rows if r["state"] == "blocked"]
    w += ["## Blocked files by lane", "", "*First owner* partitions the files. *Alone* are files blocked by this lane's", "constructs only. *Involved* are files with at least one of them."]
    table(["lane", "first owner", "alone", "involved"], [[l, sum(r["owner"] == l for r in B), sum(r["lanes"] == [l] for r in B), sum(l in r["lanes"] for r in B)] for l in LANES])
    w += ["## Constructs", "", "*Only* counts files where the construct is the single blocker."]
    every, only = n(k for r in B for k in r["blockers"]), n(r["blockers"][0] for r in B if len(r["blockers"]) == 1)
    table(["construct", "lane", "files", "only", "read by a raw lane"], [[f"`{k}`", C[k]["lane"], v, only[k] or "", ", ".join(x.rsplit("/")[-1] for x in C[k]["raw_lanes"])] for k, v in sorted(every.items(), key=lambda x: (-x[1], x[0]))])
    w += ["## Files with one blocker", ""]
    for k in sorted(only, key=lambda k: (LANES.index(C[k]["lane"]), k)):
        w += [f"- `{k}` ({C[k]['lane']}): " + ", ".join(f"`{r['path']}`" for r in B if r["blockers"] == [k])]
    w += ["", "## Files of the last survey that were decided", "", "*Pinned in* names the matrices under `docs/` that hold these exact bytes."]
    table(["file", "expected", "native", "state", "blockers", "pinned in"], [[f"`{r['path']}`", r["expected"], r["last_native"]["verdict"], r["state"], code(r["blockers"]), ", ".join(r["pinned_in"])] for r in rows if r["last_native"]["verdict"] != "undecided"])
    return "\n".join(w).replace("\n\n\n", "\n\n").rstrip() + "\n"


# What a lane's constructs build on: the second table of a lane takes these as done.
BASE = {"frontend": ["integrator"], "heap": ["frontend", "integrator"], "collections": ["frontend", "integrator"],
        "abstraction": ["frontend", "integrator", "heap"], "solver": ["frontend", "integrator", "heap"], "integrator": ["frontend"]}


def best_sets(rows, lane, base):
    """For each size, the set of the lane's constructs that leaves most of rows without a
    blocker, given base. Exact: every set of that size is tried. Yields set, files."""
    own = {k for k in C if C[k]["lane"] == lane}
    todo = [(r, frozenset(r["blockers"]) - base) for r in rows]
    todo = [(r, need) for r, need in todo if need and need <= own]
    names = sorted({k for _, need in todo for k in need}); bit = {k: 1 << i for i, k in enumerate(names)}
    count, most = collections.Counter(sum(bit[k] for k in need) for _, need in todo), 0
    for size in range(1, len(names) + 1):
        if size > 6 or math.comb(len(names), size) > 200_000: return
        top, best = 0, None
        for ks in itertools.combinations(names, size):
            m = sum(bit[k] for k in ks)
            n = sum(v for x, v in count.items() if not x & ~m)
            if n > top: top, best = n, ks
        if top > most: most = top; yield best, [r for r, need in todo if need <= set(best)]


def unlock(rows):
    """The generated part of README.md: smallest sets of constructs, per lane."""
    code = lambda ks: ", ".join(f"`{k}`" for k in ks)
    B = [r for r in rows if r["state"] == "blocked"]
    typing = [r for r in B if r["expected"] in ("type-error", "parser-error")]
    proof = [r for r in B if r not in typing]
    w = [f"### Typing files ({len(typing)}): first the `frontend` lane", "",
         "These need the construct parsed and typed, not verified, whichever lane it", "belongs to. Greedy: each step adds the constructs that unlock most per construct.", "",
         "| add | files | total |", "|---|---|---|"]
    done, total, left = set(), 0, [frozenset(r["blockers"]) for r in typing]
    for _ in range(14):
        cand = sorted({n - done for n in left}, key=sorted)
        gain = lambda m: sum(n <= done | m for n in left)
        best = max(cand, key=lambda m: (gain(m) / len(m), -len(m)))
        g = gain(best); done |= best; total += g; left = [n for n in left if not n <= done]
        w.append(f"| {code(sorted(best))} | {g} | {total} |")
    w += ["", f"### Files to verify ({len(proof)})", "",
          "Each row is the best set of its size, found by trying all of them. Rows need not", "contain each other."]
    for lane in LANES:
        base = {k for k in C if C[k]["lane"] in BASE[lane]}
        free = sum(set(r["blockers"]) <= base for r in proof)
        w += ["", f"#### {lane}", "", "By itself:", "", "| constructs | files |", "|---|---|"]
        w += [f"| {code(ks)} | {len(fs)} |" for ks, fs in best_sets(proof, lane, set())]
        w += ["", f"With all of {', '.join(BASE[lane])} done ({free} further files need nothing from this lane):", "",
              "| constructs | files | most needed from the other lanes |", "|---|---|---|"]
        for ks, fs in best_sets(proof, lane, base):
            other = collections.Counter(k for r in fs for k in r["blockers"] if k in base)
            w.append(f"| {code(ks)} | {len(fs)} | " + ", ".join(f"`{k}` {v}" for k, v in sorted(other.items(), key=lambda x: (-x[1], x[0]))[:7]) + " |")
    return "\n".join(w)


def main(repo, upstream, survey, out):
    repo, upstream = pathlib.Path(repo).resolve(), pathlib.Path(upstream).resolve()
    root = upstream / "src/test/resources/regressions"
    cite, measured = sites(repo), json.loads(pathlib.Path(survey).read_text())
    last = {r["file"]: r for r in measured["rows"]}
    words = reserved(repo)
    pins = {m.parent.relative_to(repo / "docs").as_posix(): m.read_text() for m in sorted((repo / "docs").glob("parity-*/**/manifest.json"))}
    P, rows, ignored = Packages(), [], []
    for p in sorted(root.rglob("*.gobra")):
        rel, src = p.relative_to(root).as_posix(), p.read_text(encoding="utf-8")
        ignore, notes = annotated(src)
        if ignore: ignored.append(rel); continue
        old = last.pop(rel, None)
        sha = hashlib.sha256(p.read_bytes()).hexdigest()
        if old is None or old["sha256"] != sha: raise SystemExit(f"{rel}: not the file of the survey")
        s, expected = P.scan(p), verdict(notes)
        found = {k: list(v) for k, v in s.found.items() if v}
        for t in uncovered(s, words): raise SystemExit(f"{rel}:{t.line}: refused token {t.text!r} belongs to no construct")
        for o, _, line in s.options:
            if o != "-I" and o.startswith("-"): found.setdefault(OPTIONS.get(o, "option-other"), []).append(line)
        own, files = P.follow(p, P.includes(p, s), ())
        for k, v in own.items(): found.setdefault(k, []).extend(v)
        if "function" not in found and "method" not in found and expected not in ("type-error", "parser-error"): found["package-without-function"] = [1]
        blocked = sorted(k for k in found if k in C)
        imported = {}
        for name, qs in sorted(files.items()):
            need = {k for q in qs for k in P.scan(q).found if k in C and P.scan(q).found[k]} | {k for q in qs for k in P.scans.get("own", {}).get(q, {})}
            if need: imported[name] = sorted(need)
        need = sorted(set(blocked) | {k for v in imported.values() for k in v})
        unearned = UNEARNED.get(rel, [])
        if unearned and old["exit"] != 0: raise SystemExit(f"{rel}: listed as unearned, but it was not proved")
        agree = old["exit"] != 2 and not old["wrong"] and not unearned
        if old["exit"] != 2 and not unearned: state = "disagrees" if not agree else "recheck" if need else "agrees"
        elif need: state = "blocked"
        elif {"if", "for", "label", "break", "continue"} & set(found): state = "remeasure"
        else: state = "unknown"
        rows.append({
            "path": rel, "sha256": sha, "expected": expected, "sites": [{"line": l, "error": e} for l, e in notes],
            "last_native": {"verdict": "proved, not earned" if unearned else {0: "proved", 1: "refuted", 2: "undecided"}[old["exit"]], "agrees": agree, "commit": "3be3e69"} | ({"refused_functions": unearned} if unearned else {}),
            "constructs": {k: sorted(set(found[k])) for k in sorted(found)},
            "blockers": need, "blocked_imports": imported,
            "state": state, "owner": owner(expected, need) if state == "blocked" else "none" if state in ("agrees", "remeasure") else "unknown" if state == "unknown" else "integrator",
            "pinned_in": sorted(m for m, t in pins.items() if sha in t),
            "lanes": sorted({C[b]["lane"] for b in need}, key=LANES.index),
        })
        for k in found:
            if k not in C and k not in SUPPORTED: raise SystemExit(f"{rel}: construct {k} is not classified")
    if last: raise SystemExit(f"survey rows without a file: {sorted(last)[:5]}")
    unused = set(C) - {k for r in rows for k in [*r["constructs"], *r["blockers"]]}
    if unused: raise SystemExit(f"constructs no file has: {sorted(unused)}")
    if len(rows) != 1182: raise SystemExit(f"{len(rows)} rows, not 1182")
    doc = {"gobra_commit": measured["gobra_commit"], "ignored_upstream": ignored,
           "constructs": {k: {"lane": v["lane"], "refused_at": [cite[x] for x in v["sites"]], "raw_lanes": v["raw_lanes"]} for k, v in sorted(C.items())},
           "supported": SUPPORTED, "rows": rows}
    with open(out, "w") as f:
        head = json.dumps({k: v for k, v in doc.items() if k != "rows"}, indent=1)[:-2]
        f.write(head + ',\n "rows": [\n' + ",\n".join("  " + json.dumps(r) for r in rows) + "\n ]\n}\n")
    pathlib.Path(out).with_name("SUMMARY.md").write_text(summary(rows))
    readme, mark = pathlib.Path(out).with_name("README.md"), "<!-- generated by blockers.py: {} -->"
    if readme.exists():
        head, rest = readme.read_text().split(mark.format("begin"))
        readme.write_text(head + mark.format("begin") + "\n" + unlock(rows) + "\n" + mark.format("end") + rest.split(mark.format("end"))[1])
    n = collections.Counter
    print("rows", len(rows), dict(n(r["state"] for r in rows)))
    print("owner", dict(n(r["owner"] for r in rows)))


if __name__ == "__main__":
    if len(sys.argv) != 5: raise SystemExit(__doc__)
    main(*sys.argv[1:])
