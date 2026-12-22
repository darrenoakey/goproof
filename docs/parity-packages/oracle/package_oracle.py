"""Independent oracle for packages of several files, imports, constants and calls.

Shares no code with the verifier. It parses the text itself and resolves names as
Gobra v26.09 does (NameResolution.scala, IdTyping.scala, PackageResolver.scala):

- locals first, then the package's own names and the file's import qualifiers,
  then unqualified imports; an import counts only in its own file;
- a name defined twice is an error at each definition and at each use;
- a name that two unqualified imports have is an error only where it is used;
- an unqualified import never hides or clashes with a name of the package.

Functions are straight-line. A call checks `requires` and then knows only what
`ensures` says. One rule is native's own and stricter than Gobra: a function is
proved only if every function it calls is, also in an imported package, whose
bodies Gobra does not check.

Every value is a number or one unknown per call without a full `ensures`, so a
program is decided exactly.

Usage: package_oracle.py check PACKAGES_DIR | generate [SEED]
"""
import json, pathlib, random, re, sys

TOKEN = re.compile(r'\s+|//[^\n]*|"[^"\n]*"|:=|==|!=|<=|>=|&&|\|\||\d+|\w+|.')
LEVELS = [('||',), ('&&',), ('==', '!=', '<', '<=', '>', '>='), ('+', '-'), ('*',)]
ERROR = object()

class Unsupported(Exception): pass

def lex(text):
    out, line = [], 1
    for t in TOKEN.findall(text):
        if '\n' in t:
            if out and re.match(r'(\w+|\)|\}|".*)$', out[-1][0]): out.append((';', line))
            line += t.count('\n')
        elif not t.isspace() and not t.startswith('//'): out.append((t, line))
    return out + [(';', line), ('', line)]

class File:
    """imports: (line, qualifier or None or '.', path); consts: (line, name, expr); funcs: dict"""
    def __init__(self, name, text):
        self.name, self.t, self.i = name, lex(text), 0
        self.imports, self.consts, self.funcs = [], [], []
        self.eat('package'); self.package = self.next(); self.skip()
        while self.peek():
            if self.peek() == 'import': self.group(self.imp)
            elif self.peek() == 'const': self.group(self.const)
            else: self.func()
            self.skip()
    def peek(self, k=0): return self.t[self.i + k][0]
    def line(self): return self.t[self.i][1]
    def next(self): self.i += 1; return self.t[self.i - 1][0]
    def eat(self, w):
        if self.next() != w: raise Unsupported(f'{self.name}:{self.t[self.i-1][1]}: want {w}')
    def skip(self):
        while self.peek() == ';': self.i += 1
    def group(self, one):
        self.next()
        if self.peek() != '(': return one()
        self.next(); self.skip()
        while self.peek() != ')': one(); self.skip()
        self.next()
    def imp(self):
        line, q = self.line(), None
        if not self.peek().startswith('"'): q = self.next()
        self.imports.append((line, q, self.next().strip('"')))
    def const(self):
        line, name = self.line(), self.next()
        if self.peek() in ('int', 'bool'): self.next()
        self.eat('='); self.consts.append((line, name, self.expr()))
    def expr(self, n=0):
        if n == len(LEVELS): return self.unary()
        a = self.expr(n + 1)
        while self.peek() in LEVELS[n]: line = self.line(); a = (self.next(), a, self.expr(n + 1))
        return a
    def unary(self):
        line, t = self.line(), self.next()
        if t in ('!', '-'): return (t, self.unary())
        if t == '(': e = self.expr(); self.eat(')'); return e
        if t.isdigit(): return ('lit', int(t))
        if t in ('true', 'false'): return ('lit', t == 'true')
        if not re.match(r'[A-Za-z]\w*$', t): raise Unsupported(t)
        name = ('name', line, None, t)
        if self.peek() == '.': self.next(); name = ('name', line, t, self.next())
        if self.peek() != '(': return name
        self.next(); args = []
        while self.peek() != ')':
            args.append(self.expr())
            if self.peek() == ',': self.next()
        self.next()
        return ('call', line, name, args)
    def fields(self):
        self.eat('('); out = []
        while self.peek() != ')':
            out.append(self.next())
            if self.peek() == ',': self.next(); continue
            self.eat('int')
            if self.peek() == ',': self.next()
        self.next(); return out
    def func(self):
        spec = []
        while self.peek() in ('requires', 'ensures'):
            line, k = self.line(), self.next(); spec.append((k, line, self.expr())); self.skip()
        line = self.line(); self.eat('func'); name = self.next()
        params, results = self.fields(), self.fields() if self.peek() == '(' else []
        self.eat('{'); self.skip(); body = []
        while self.peek() != '}':
            line2, t = self.line(), self.peek()
            if t == 'assert': self.next(); body.append(('assert', line2, self.expr()))
            elif t == 'var': self.next(); body.append(('new', line2, self.next(), ('lit', 0))); self.eat('int')
            elif t == 'return': self.next(); body.append(('set', line2, results[0], self.expr()))
            elif self.peek(1) in (':=', '='): self.next(); body.append(('new' if self.next() == ':=' else 'set', line2, t, self.expr()))
            else: body.append(('do', line2, self.expr()))
            self.skip()
        self.next()
        self.funcs.append({'line': line, 'name': name, 'params': params, 'results': results, 'spec': spec, 'body': body, 'file': self})

class Package:
    def __init__(self, sources, load):
        self.files = [File(n, t) for n, t in sorted(sources.items())]
        self.name = self.files[0].package
        if any(f.package != self.name for f in self.files): raise Unsupported('two packages')
        self.own, self.errors, self.state = {}, set(), {}
        for f in self.files:
            f.named, f.dots = {}, []
            for line, q, path in f.imports:
                p = load(path)
                if p.errors: raise Unsupported('imported package has errors')
                if q == '.': f.dots.append(p)
                else: f.named.setdefault(q or p.name, []).append((line, p))
            for d in f.consts: self.own.setdefault(d[1], []).append((f, d[0], ('const', d[2], f)))
            for d in f.funcs: self.own.setdefault(d['name'], []).append((f, d['line'], ('func', d)))
        for ds in self.own.values():
            if len(ds) > 1: self.errors |= {(f.name, line) for f, line, _ in ds}
        for f in self.files:
            for ps in f.named.values():
                if len(ps) > 1: self.errors |= {(f.name, line) for line, _ in ps}
        for f in self.files:
            for _, _, e in f.consts: self.names(f, e, ())
            for d in f.funcs:
                known = set(d['params'] + d['results'])
                for _, _, e in d['spec']: self.names(f, e, known)
                for st in d['body']:
                    self.names(f, st[-1], known)
                    if st[0] == 'new': known = known | {st[2]}
                    if st[0] == 'set' and st[2] not in known: raise Unsupported('assignment')

    def find(self, f, q, name):
        """The definition, or None after an error."""
        if q:
            ps = f.named.get(q, [])
            ds = ps[0][1].own.get(name, []) if len(ps) == 1 else []
        else:
            ds = self.own.get(name) or [d for p in {id(p): p for p in f.dots}.values() for d in p.own.get(name, [])] * 1
            if not self.own.get(name) and len(f.dots) > len({id(p) for p in f.dots}): ds = ds * 2  # the same package twice is ambiguous as well
        return (ds[0][2], ps[0][1] if q else next((p for p in [self] + f.dots if name in p.own))) if len(ds) == 1 else None
    def names(self, f, e, local):
        if e[0] == 'name':
            if not (e[2] is None and e[3] in local) and self.find(f, e[2], e[3]) is None: self.errors.add((f.name, e[1]))
        elif e[0] == 'call':
            self.names(f, e[2], ())
            for a in e[3]: self.names(f, a, local)
        elif e[0] != 'lit':
            for a in e[1:]: self.names(f, a, local)

    # values: a number, a bool, or (unknown, offset)
    def value(self, f, e, env):
        k = e[0]
        if k == 'lit': return e[1]
        if k == 'name':
            if e[2] is None and e[3] in env: return env[e[3]]
            d, home = self.find(f, e[2], e[3])
            if d[0] != 'const': raise Unsupported('function as a value')
            return home.value(d[2], d[1], {})
        if k == '!': return not self.value(f, e[1], env)
        if k == '-' and len(e) == 2: return arith('*', -1, self.value(f, e[1], env))
        if k == 'call': raise Unsupported('call inside an expression')
        a, b = self.value(f, e[1], env), self.value(f, e[2], env)
        if k == '&&': return both(a, b)
        if k == '||': return True if a is True or b is True else False if a is False and b is False else None
        if k in '+-*': return arith(k, a, b)
        d = arith('-', a, b) if not isinstance(a, bool) else (0 if a == b else 1)
        if isinstance(d, tuple): return None
        return {'==': d == 0, '!=': d != 0, '<': d < 0, '<=': d <= 0, '>': d > 0, '>=': d >= 0}[k]

    def judge(self, d):
        """('proved', None) | ('refuted', line, kind) | ('undecided', None)"""
        if d['name'] in self.state: return self.state[d['name']]
        self.state[d['name']] = ('undecided', None)
        self.state[d['name']] = out = self.run(d)
        return out
    def run(self, d):
        f, blocked, fresh = d['file'], False, 0
        args = {p: (d['name'] + '.' + p, 0) for p in d['params']}
        env = {**args, **{r: 0 for r in d['results']}}
        least = {}
        for k, _, e in d['spec']:
            if k == 'requires':
                if e[0] != '>=' or e[1][0] != 'name' or e[2][0] != 'lit': raise Unsupported('requires')
                least[args[e[1][3]][0]] = e[2][1]
        def holds(v, e, f, env):
            """Is a condition with value v certain? A bound on a parameter may decide it."""
            if v is not None: return v
            if e[0] == '>=':
                x = self.value(f, e[1], env) if f in self.files else None
                y = e[2][1] if e[2][0] == 'lit' else None
                return isinstance(x, tuple) and y is not None and x[0] in least and least[x[0]] + x[1] >= y
            return False
        for st in d['body']:
            e = st[-1]
            if e[0] == 'call':
                c, home = self.find(f, e[2][2], e[2][3])
                if c[0] != 'func': raise Unsupported('call of a constant')
                c = c[1]; values = dict(zip(c['params'], [self.value(f, a, env) for a in e[3]]))
                if len(values) != len(c['params']) or len(e[3]) != len(c['params']): raise Unsupported('arity')
                for k, _, q in c['spec']:
                    if k == 'requires':
                        v = home.value(c['file'], q, values); x = values[q[1][3]]
                        if v is None: v = x[0] in least and least[x[0]] + x[1] >= q[2][1]
                        if not v: return ('refuted', e[1], 'precondition_error:assertion_error')
                fresh += 1; result = (f'call{fresh}', 0)
                for k, _, q in c['spec']:
                    if k == 'ensures':
                        if q[0] != '==' or q[1] != ('name', q[1][1], None, c['results'][0]): raise Unsupported('ensures')
                        result = home.value(c['file'], q[2], values)
                blocked = blocked or home.judge(c)[0] != 'proved'
                v = result
            elif st[0] == 'assert':
                if not holds(self.value(f, e, env), e, f, env): return ('refuted', st[1], 'assert_error:assertion_error')
                continue
            else: v = self.value(f, e, env)
            if st[0] != 'do': env = {**env, st[2]: v}
        for k, line, e in d['spec']:
            if k == 'ensures' and not holds(self.value(f, e, {**args, **{r: env[r] for r in d['results']}}), e, f, env): return ('refuted', line, 'postcondition_error:assertion_error')
        return ('undecided', None) if blocked else ('proved', None)

def both(a, b): return False if a is False or b is False else True if a is True and b is True else None
def arith(k, a, b):
    if isinstance(a, bool) or isinstance(b, bool): raise Unsupported('bool arithmetic')
    if not isinstance(a, tuple) and not isinstance(b, tuple): return {'+': a + b, '-': a - b, '*': a * b}[k]
    if k == '*':
        if isinstance(a, tuple): a, b = b, a
        if a == 1: return b
        raise Unsupported('scaled unknown')
    if isinstance(a, tuple) and not isinstance(b, tuple): return (a[0], a[1] + (b if k == '+' else -b))
    if k == '+' and isinstance(b, tuple) and not isinstance(a, tuple): return (b[0], b[1] + a)
    if k == '-' and isinstance(a, tuple) and isinstance(b, tuple) and a[0] == b[0]: return a[1] - b[1]
    raise Unsupported('two unknowns')

def decide(files, roots):
    """files: path -> text, below the include directory"""
    done, busy = {}, set()
    def load(path):
        if path in busy: raise Unsupported('import cycle')
        if path not in done:
            busy.add(path)
            src = {n: t for n, t in files.items() if '/' in n and n.rsplit('/', 1)[0] == path}
            if not src: raise Unsupported('no such package')
            done[path] = Package(src, load); busy.discard(path)
        return done[path]
    p = Package({n: files[n] for n in roots}, load)
    if p.errors: return {'exit': 1, 'type_errors': sorted(map(list, p.errors)), 'functions': {}}
    out = {}
    for f in p.files:
        for d in f.funcs:
            r = p.judge(d); out[d['name']] = {'status': r[0]} | ({'file': f.name, 'line': r[1], 'kind': r[2]} if r[0] == 'refuted' else {})
    s = {x['status'] for x in out.values()}
    return {'exit': 1 if 'refuted' in s else 0 if s == {'proved'} else 2, 'type_errors': [], 'functions': out}

def check(root):
    root = pathlib.Path(root); bad = 0
    for c in json.load(open(root / 'manifest.json'))['cases']:
        files = {n: (root / c['dir'] / n).read_text() for n in c['files']}
        want = sorted([d['file'], d['line'], d['kind']] for d in c['reference'].get('diagnostics', []))
        try: r = decide(files, c['roots'])
        except Unsupported as e: print(c['id'], 'outside this oracle:', e); bad += 1; continue
        got = sorted([[f, l, 'type_error'] for f, l in r['type_errors']] + [[x['file'], x['line'], x['kind']] for x in r['functions'].values() if x['status'] == 'refuted'])
        ok = got == want and (want or r['exit'] == 0); bad += not ok
        print(c['id'], 'agrees' if ok else f'DISAGREES {got} {want}')
    raise SystemExit(bool(bad))

# ---- generation
def program(r):
    pkgs, files, info = [], {}, {}
    def constants(names, visible):
        """declarations, with int values and bool values among visible (text, is int)"""
        out = []
        for n in names:
            is_int = n[0] != 'B'
            ints, bools = [v for v, k in visible if k], [v for v, k in visible if not k]
            a = r.choice(ints) if ints and r.random() < .5 else str(r.randrange(1, 9))
            e = r.choice([a, f'{a} + {r.randrange(1, 5)}', f'{a} * 2', f'{a} - 3']) if is_int else r.choice([f'{a} > {r.randrange(9)}', f'{a} == {a}', 'true', 'false', f'!({a} < 4)'] + bools)
            out.append(f'const {n}{r.choice(["", "", " int" if is_int else " bool"])} = {e}')
            visible = visible + [(n, is_int)]
        return out, visible
    def function(name, visible, callees):
        k = r.randrange(1, 6); wrong = r.random() < .15; c = r.choice([v for v, i in visible if i] + [str(k)])
        spec, need = [], r.random() < .4
        if need: spec.append('requires n >= 0')
        body = [f'r = n + {c}']
        if callees and r.random() < .4:
            g, gneed = r.choice(callees); body = [f'r = {g}({r.choice(["n", "n + 1"])})', f'r = r + {k}']
            if gneed and not need and r.random() < .8: spec.append('requires n >= 0'); need = True
            m = k  # settled below by running it
            spec.append(('later', body))
        elif r.random() < .85: spec.append(f'ensures r == n + {c}' + (' + 1' if wrong else ''))
        return name, need, spec, body
    paths = r.sample(['bar', 'lib/foo', 'baz'], r.choice([0, 1, 1, 2, 2]))
    exports = {}
    pool = ['A', 'C', 'D', 'B1', 'B2']
    for path in paths:
        ns = r.sample(pool, r.randrange(1, 4)); decl, visible = constants(ns, [])
        split = r.random() < .4; name = path.split('/')[-1]; parts = [[], []]
        for d in decl: parts[split and r.random() < .5].append(d)
        fs = []
        for n in r.sample(['f', 'g', 'h'], r.randrange(0, 3)):
            _, need, spec, body = function(n, visible, [])
            parts[split and r.random() < .5].append('\n'.join([s for s in spec if isinstance(s, str)] + [f'func {n}(n int) (r int) {{'] + ['\t' + b for b in body] + ['}']))
            fs.append((n, need))
        for i, part in enumerate(parts):
            if part or i == 0: r.shuffle(part); files[f'{path}/{name}{i}.gobra'] = f'package {name}\n\n' + '\n\n'.join(part) + '\n'
        exports[path] = (name, visible, fs)
    own, own_visible = constants(r.sample(pool, r.randrange(0, 3)), [])
    roots = [f'm{i}.gobra' for i in range(r.choice([1, 2, 2, 3]))]
    parts = {n: {'imports': [], 'visible': [], 'calls': [], 'body': []} for n in roots}
    for n in roots:
        for path in paths:
            if r.random() < .3: continue
            name, visible, fs = exports[path]; how = r.choice(['', '', '. ', 'q '])
            if how == 'q ': how = r.choice(['q', 'z']) + ' '
            for _ in range(2 if r.random() < .06 else 1): parts[n]['imports'].append(f'import {how}"{path}"')
            pre = '' if how == '. ' else (how.strip() or name) + '.'
            hidden = {v for v, _ in own_visible} if not pre else set()
            parts[n]['visible'] += [(pre + v, k) for v, k in visible if v not in hidden]; parts[n]['calls'] += [(pre + f, need) for f, need in fs]
    for d in own: parts[r.choice(roots)]['body'].append(d)
    mine = []
    for i in range(r.randrange(0, 3)):
        n = r.choice(roots); name, need, spec, body = function(f'w{i}', own_visible + parts[n]['visible'], parts[n]['calls'] + mine)
        parts[n]['body'].append('\n'.join(['ensures r == n + %d' % r.randrange(1, 12) if not isinstance(s, str) else s for s in spec] + [f'func {name}(n int) (r int) {{'] + ['\t' + b for b in body] + ['}'])); mine.append((name, need))
    others = [v for n in roots for v in parts[n]['visible']]
    for i in range(r.randrange(1, 4)):
        n = r.choice(roots); see = own_visible + parts[n]['visible']; b = ['var x int']
        for _ in range(r.randrange(1, 4)):
            ints, bools = [v for v, k in see if k], [v for v, k in see if not k]; k = r.random()
            if k < .04: b.append(f'assert {r.choice(["Nope", "q.Nope", "bar.Nope", "nope.A"])} == 1')
            elif k < .09 and others: v, is_int = r.choice(others); b.append(f'assert {v} == @' if is_int else f'assert {v}')
            elif k < .40 and parts[n]['calls'] + mine: b.append(f'x = {r.choice(parts[n]["calls"] + mine)[0]}({r.choice(["0", "2", "-1", "x", "x + 1", "3"])})'); b.append('assert x == @')
            elif k < .50: b.append(f'x = {r.choice(ints + ["4"])} + {r.randrange(4)}'); b.append('assert x == @')
            elif bools and k < .65: b.append(f'assert {r.choice(["", "!"])}{r.choice(bools)}')
            elif ints: b.append(f'assert {r.choice(ints)} {r.choice(["==", "==", "!=", "<", ">="])} @')
            else: b.append('assert 1 < @')
        parts[n]['body'].append(f'func t{i}() {{\n' + '\n'.join('\t' + x for x in b) + '\n}')
    if r.random() < .06 and own: parts[r.choice(roots)]['body'].append(own[0])
    for n in roots:
        r.shuffle(parts[n]['body'])
        files[n] = 'package main\n\n' + ''.join(i + '\n' for i in parts[n]['imports']) + '\n' + '\n\n'.join(parts[n]['body']) + '\n'
    return files, roots

def settle(r, files, roots):
    """Replace each @ by the value that makes the assertion true, mostly."""
    files = dict(files)
    for n in roots:
        while '@' in files[n]:
            line = files[n][:files[n].index('@')].count('\n') + 1
            for v in range(-6, 45):
                t = {**files, n: files[n].replace('@', str(v), 1)}
                probe = {k: re.sub(r'(?m)^\tassert .*@.*$', '\tassert true', x) if k in roots else x for k, x in t.items()}
                try: res = decide(probe, roots)
                except Unsupported: raise
                if res['type_errors'] or not any(x.get('line') == line and x.get('file') == n for x in res['functions'].values()): break
            if r.random() < .12: v += 1
            files[n] = files[n].replace('@', str(v), 1)
    return files

def generate(seed):
    r, kept, counts, seen = random.Random(seed), [], {}, set()
    quota = {'type_error': 60, 'proved': 60, 'undecided': 30, 'assert_error': 35, 'precondition_error': 15, 'postcondition_error': 15}
    while any(counts.get(k, 0) < n for k, n in quota.items()):
        try:
            files, roots = program(r); files = settle(r, files, roots); d = decide(files, roots)
        except (Unsupported, StopIteration): continue
        kinds = [x['kind'].split(':')[0] for x in d['functions'].values() if x['status'] == 'refuted']
        k = 'type_error' if d['type_errors'] else kinds[0] if kinds else 'proved' if d['exit'] == 0 else 'undecided'
        key = json.dumps(files, sort_keys=True)
        if key in seen or counts.get(k, 0) >= quota[k] or len(files) < 2: continue
        seen.add(key); counts[k] = counts.get(k, 0) + 1
        kept.append({'files': files, 'roots': roots, **d})
    json.dump({'programs': kept}, sys.stdout, indent=1); print()

if __name__ == '__main__':
    if sys.argv[1] == 'check': check(sys.argv[2])
    else: generate(int(sys.argv[2]) if len(sys.argv) > 2 else 20261222)
