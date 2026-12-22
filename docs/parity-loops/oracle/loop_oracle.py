"""Independent oracle for int functions whose loops contain if, break and continue.

Shares no code with the verifier. It parses the program text itself and executes
it over sets of concrete states, using the rules Gobra gives a loop:

- the invariants hold on entry; then every variable that reachable code of the
  loop assigns is forgotten and the invariants are assumed;
- `continue` runs the post statement and then the invariants must hold;
- `break` leaves with the state it has, without the invariants;
- code after a jump never runs, and what it assigns is not forgotten;
- `/` truncates towards zero and `%` takes the sign of the left operand.

Forgotten integers range over BOX. A failure found there is a real one. The
answer "proved" is given only if the invariants of each loop bound every integer
it forgets inside BOX, so that nothing was left out. Otherwise the program is
undecided and is not used. Viper's sources leave open whether a variable that is
assigned only on a path out of a loop is forgotten, so a program whose outcome
depends on that is not used either.

`points` lists every (line, error id) that can fail with nothing before it on
the same path failing. A verifier must report one of them. Termination measures
are parsed and ignored: this oracle says nothing about them.

Usage: loop_oracle.py check REFERENCE_DIR     compare with the pinned fixtures
       loop_oracle.py generate [SEED]         write generated programs
"""
import json, pathlib, random, re, sys

BOX = range(-3, 13)
TOKEN = re.compile(r'\s+|//[^\n]*|==>|:=|\+\+|--|\+=|-=|==|!=|<=|>=|&&|\|\||\d+|\w+|.')
ENDS = re.compile(r'^(\w+|\)|\}|\+\+|--)$')

class Unsupported(Exception):
    pass

# ---- parsing
def lex(text):
    out, line = [], 1
    for t in TOKEN.findall(text):
        if '\n' in t or t == '\n':
            if out and ENDS.match(out[-1][0]):
                out.append((';', line))
            line += t.count('\n')
        elif not t.isspace() and not t.startswith('//'):
            out.append((t, line))
    return out + [(';', line), ('', line)]

class Parser:
    LEVELS = [('||',), ('&&',), ('==', '!=', '<', '<=', '>', '>='), ('+', '-'), ('*', '/', '%')]

    def __init__(self, text):
        self.t, self.i, self.loops, self.count = lex(text), 0, [], 0

    def peek(self): return self.t[self.i][0]
    def line(self): return self.t[self.i][1]
    def next(self, want=None):
        t = self.t[self.i][0]
        if want is not None and t != want:
            raise Unsupported(f'line {self.line()}: want {want!r}, got {t!r}')
        self.i += 1
        return t
    def skip(self):
        while self.peek() == ';': self.i += 1

    def expr(self):
        a = self.level(0)
        if self.peek() == '==>':
            self.next()
            return ('==>', a, self.expr())
        return a
    def level(self, n):
        if n == len(self.LEVELS): return self.unary()
        a = self.level(n + 1)
        while self.peek() in self.LEVELS[n]:
            a = (self.next(), a, self.level(n + 1))
        return a
    def unary(self):
        t = self.next()
        if t == '-' and self.peek().isdigit(): return ('lit', -int(self.next()))
        if t in ('!', '-'): return (t, self.unary())
        if t == '(':
            e = self.expr(); self.next(')'); return e
        if t.isdigit(): return ('lit', int(t))
        if t in ('true', 'false'): return ('lit', t == 'true')
        if not re.match(r'[A-Za-z_]\w*$', t) or self.peek() in ('(', '[', '.'): raise Unsupported(t)
        return ('var', t)

    def clauses(self, kinds):
        out = []
        while self.peek() in kinds:
            line, kind = self.line(), self.next()
            e = None if kind == 'decreases' and self.peek() == ';' else self.expr()
            self.next(';'); self.skip()
            out.append((kind, line, e))
        return out

    def program(self):
        self.next('package'); self.next(); self.skip()
        out = []
        while self.peek():
            spec = self.clauses(('requires', 'ensures', 'decreases'))
            self.next('func'); name = self.next()
            params, results = self.fields(), self.fields() if self.peek() == '(' else []
            self.loops = []
            out.append({'name': name, 'spec': spec, 'params': params, 'results': results, 'body': self.block()})
            self.skip()
        return out
    def fields(self):
        self.next('('); names = []
        while self.peek() != ')':
            names.append(self.next())
            if self.peek() == ',': self.next(); continue
            self.next('int')
            if self.peek() == ',': self.next()
        self.next(')')
        return names
    def block(self):
        self.next('{'); out = []; self.skip()
        while self.peek() != '}':
            out.append(self.statement()); self.skip()
        self.next('}')
        return out
    def simple(self):
        line, name = self.line(), self.next()
        op = self.next()
        if op in ('++', '--'): return ('set', line, name, (op[0], ('var', name), ('lit', 1)))
        if op in ('+=', '-='): return ('set', line, name, (op[0], ('var', name), self.expr()))
        if op not in ('=', ':='): raise Unsupported(f'line {line}: {op}')
        return ('new' if op == ':=' else 'set', line, name, self.expr())
    def jump(self, kind, line):
        label = None if self.peek() == ';' else self.next()
        for number, name in reversed(self.loops):
            if label in (None, name): return (kind, line, number)
        raise TypeError((line, 'type_error'))
    def statement(self, label=None):
        line, t = self.line(), self.peek()
        if t == 'assert':
            self.next(); return ('assert', line, self.expr())
        if t in ('break', 'continue'):
            self.next(); return self.jump(t, line)
        if t == 'var':
            self.next(); name = self.next()
            typed = self.peek() == 'int' and self.next()
            if self.peek() == '=': self.next(); return ('new', line, name, self.expr())
            if not typed: raise Unsupported('var')
            return ('new', line, name, ('lit', 0))
        if t == 'if':
            self.next(); cond = self.expr(); yes = self.block(); no = []
            if self.peek() == 'else':
                self.next(); no = [self.statement()] if self.peek() == 'if' else self.block()
            return ('if', line, cond, yes, no)
        if t in ('invariant', 'decreases', 'for'):
            return self.loop(label)
        if self.t[self.i + 1][0] == ':':
            self.next(); self.next(':'); self.skip()
            return self.statement(t)
        return self.simple()
    def loop(self, label):
        spec = self.clauses(('invariant', 'decreases'))
        line = self.line(); self.next('for')
        init = post = None; cond = ('lit', True)
        if self.peek() == ';' or self.t[self.i + 1][0] in (':=', '='):
            if self.peek() != ';': init = self.simple()
            self.next(';')
            if self.peek() != ';': cond = self.expr()
            self.next(';')
            if self.peek() != '{': post = self.simple()
        elif self.peek() != '{':
            cond = self.expr()
        self.count += 1; number = self.count
        self.loops.append((number, label)); body = self.block(); self.loops.pop()
        return ('for', line, number, [(l, e) for k, l, e in spec if k == 'invariant'], init, cond, post, body)

# ---- which variables a loop forgets
def paths(stmts):
    """Syntactic paths as {(outcome, assigned names)}."""
    live, done = {frozenset()}, set()
    for st in stmts:
        if not live: break
        if st[0] in ('set', 'new'): live = {a | {st[2]} for a in live}
        elif st[0] in ('break', 'continue'):
            done |= {((st[0], st[2]), a) for a in live}; live = set()
        elif st[0] in ('if', 'for'):
            ends = paths(st[3]) | paths(st[4]) if st[0] == 'if' else loop_paths(st)
            after = {b for o, b in ends if o == 'next'}
            done |= {(o, a | b) for a in live for o, b in ends if o != 'next'}
            live = {a | b for a in live for b in after}
    return done | {('next', a) for a in live}

def loop_ends(st):
    _, _, number, _, _, _, post, body = st
    ends = paths(body)
    back = [a for o, a in ends if o in ('next', ('continue', number))]
    stay = frozenset().union(*back) | ({post[2]} if post and back else set())
    return ends, stay

def loop_paths(st):
    ends, stay = loop_ends(st)
    start = stay | ({st[4][2]} if st[4] else set())
    out = {('next', start)}
    for o, a in ends:
        if o == ('break', st[2]): out.add(('next', start | a))
        elif o != 'next' and o[1] != st[2]: out.add((o, start | a))
    return out

def forgotten(st, every):
    ends, stay = loop_ends(st)
    return stay.union(*[a for _, a in ends]) if every else stay

# ---- execution over sets of states. A state is a tuple in the order of names.
def quo(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q
def rem(a, b): return a - b * quo(a, b)

def code(e, names):
    k = e[0]
    if k == 'lit': return f'({e[1]!r})'
    if k == 'var': return f's[{len(names) - 1 - names[::-1].index(e[1])}]'
    a = [code(x, names) for x in e[1:]]
    if k == '!': return f'(not {a[0]})'
    if len(a) == 1: return f'(-{a[0]})'
    if k == '==>': return f'(not {a[0]} or {a[1]})'
    if k in '/%':
        if e[2][0] != 'lit' or e[2][1] == 0: raise Unsupported('divisor')
        return f'{"quo" if k == "/" else "rem"}({a[0]}, {a[1]})'
    return f'({a[0]} {({"&&": "and", "||": "or"}).get(k, k)} {a[1]})'

class Run:
    def __init__(self, every):
        self.every, self.points, self.exact = every, set(), True
    def fn(self, e, names):
        return eval('lambda s: ' + code(e, names), {'quo': quo, 'rem': rem})
    def check(self, e, names, states, line, kind):
        f = self.fn(e, names)
        good = {s for s in states if f(s)}
        if len(good) != len(states): self.points.add((line, kind + ':assertion_error'))
        return good
    def block(self, stmts, names, states):
        names, depth, out = list(names), len(names), {}
        def leave(o, ss):
            if ss: out.setdefault(o, set()).update(s[:depth] for s in ss)
        for st in stmts:
            if not states: break
            k = st[0]
            if k in ('set', 'new'):
                f = self.fn(st[3], names)
                if k == 'new': states = {s + (f(s),) for s in states}; names.append(st[2])
                else:
                    if st[2] not in names: raise Unsupported(st[2])
                    i = len(names) - 1 - names[::-1].index(st[2])
                    states = {s[:i] + (f(s),) + s[i + 1:] for s in states}
            elif k == 'assert': states = self.check(st[2], names, states, st[1], 'assert_error')
            elif k in ('break', 'continue'): leave((k, st[2]), states); states = set()
            else:
                if k == 'if':
                    f = self.fn(st[2], names)
                    parts = [self.block(b, names, {s for s in states if bool(f(s)) == w}) for b, w in ((st[3], True), (st[4], False))]
                else: parts = [self.loop(st, names, states)]
                states = set()
                for p in parts:
                    for o, ss in p.items():
                        if o == 'next': states |= ss
                        else: leave(o, ss)
        leave('next', states)
        return out
    def loop(self, st, names, states):
        _, _, number, invariants, init, cond, post, body = st
        depth, names = len(names), list(names)
        if init:
            states = self.block([init], names, states)['next'] if init[0] == 'set' else {s + (self.fn(init[3], names)(s),) for s in states}
            if init[0] == 'new': names.append(init[2])
        for line, e in invariants: states = self.check(e, names, states, line, 'invariant_establishment_error')
        holds = [self.fn(e, names) for _, e in invariants]
        bounds = {}
        for _, e in invariants: box(e, bounds)
        for name in sorted(forgotten(st, self.every) & set(names)):
            i = len(names) - 1 - names[::-1].index(name)
            sample = next(iter(states), None)
            if sample is None: break
            domain = (False, True) if isinstance(sample[i], bool) else BOX
            if domain is BOX and not (bounds.get((name, '>'), -99) >= BOX[0] and bounds.get((name, '<'), 99) <= BOX[-1]): self.exact = False
            states = {s[:i] + (v,) + s[i + 1:] for s in states for v in domain}
        states = {s for s in states if all(h(s) for h in holds)}
        f, out = self.fn(cond, names), {}
        def leave(o, ss):
            if ss: out.setdefault(o, set()).update(s[:depth] for s in ss)
        leave('next', {s for s in states if not f(s)})
        again = set()
        for o, ss in self.block(body, names, {s for s in states if f(s)}).items():
            if o in ('next', ('continue', number)): again |= ss
            else: leave('next' if o == ('break', number) else o, ss)
        if post and again: again = self.block([post], names, again)['next']
        for line, e in invariants: again = self.check(e, names, again, line, 'invariant_preservation_error')
        return out

def box(e, bounds):
    """Constant bounds among the top-level conjuncts."""
    if e[0] == '&&': box(e[1], bounds); box(e[2], bounds)
    elif e[0] in ('<=', '=='):
        a, b = e[1:]
        if a[0] == 'lit' and b[0] == 'var': bounds[b[1], '>'] = max(a[1], bounds.get((b[1], '>'), -99))
        if b[0] == 'lit' and a[0] == 'var': bounds[a[1], '<'] = min(b[1], bounds.get((a[1], '<'), 99))
        if e[0] == '==' and b[0] == 'lit' and a[0] == 'var': bounds[a[1], '>'] = max(b[1], bounds.get((a[1], '>'), -99))

def execute(fn, every):
    r = Run(every); names = fn['params'] + fn['results']
    states = {()}
    for _ in fn['params']: states = {s + (v,) for s in states for v in BOX}
    states = {s + (0,) * len(fn['results']) for s in states}
    bounds = {}
    for k, _, e in fn['spec']:
        if k == 'requires': states = {s for s in states if r.fn(e, names)(s)}; box(e, bounds)
    for p in fn['params']:
        if not (bounds.get((p, '>'), -99) >= BOX[0] and bounds.get((p, '<'), 99) <= BOX[-1]): r.exact = False
    if not states: raise Unsupported('empty requires')
    entry = len(fn['params'])
    end = r.block(fn['body'], names, states).get('next', set())
    for k, line, e in fn['spec']:
        if k == 'ensures': end = r.check(e, names, end, line, 'postcondition_error')
    return r

def decide(fn):
    """(verdict, points, exact)"""
    a, b = execute(fn, True), execute(fn, False)
    points = sorted(a.points)
    exact = a.points == b.points and (bool(points) or a.exact and b.exact)
    return ('counterexample' if points else 'proved'), points, exact

# ---- the pinned fixtures
def annotated(text):
    lines, out = text.splitlines(), []
    for i, l in enumerate(lines):
        if m := re.fullmatch(r'\s*//:: ExpectedOutput\((.*)\)\s*', l): out.append((i + 2, m[1]))
    return out

def check(ref):
    for p in sorted(pathlib.Path(ref).glob('*.gobra')):
        text = p.read_text(); want = annotated(text)
        try:
            got, exact = [], True
            for fn in Parser(text).program():
                _, points, e = decide(fn); got.append(points); exact = exact and e
        except TypeError as e: got, exact = [[e.args[0]]], True
        except Unsupported as e:
            print(f'{p.stem}: outside this oracle ({e})'); continue
        # Upstream stops at one failure per function: it must be a possible one,
        # and a function without an annotation must have none.
        failing = [ps for ps in got if ps]
        same = len(failing) == len(want) and all(any(l == m and k.startswith(w) for l, k in ps) for ps, (m, w) in zip(failing, want))
        print(f'{p.stem}: {"agrees" if same else "DISAGREES"}{"" if exact else " (searched, not decided)"} {failing}')
        if not same: raise SystemExit(1)

# ---- generated programs
def pick(r, *options): return r.choice(options)

def body(r, depth, scope, loops, budget):
    """Lines of a block. scope: assignable names. loops: (label, own) of the loops around it."""
    out = []
    for _ in range(r.randrange(1, 3 + (depth == 0))):
        k, v = r.random(), r.choice(scope)
        w = r.choice(scope)
        if k < .45: out.append(pick(r, f'{v}++', f'{v} += {r.randrange(1, 3)}', f'{v}--', f'{v} = {w}', f'{v} = {r.randrange(4)}', f'{v} = {w} + 1', f'{v} = {w} / 2', f'{v} = {w} % 2'))
        elif k < .75 and loops:
            a = r.choice(scope + [l[2] for l in loops if l[2]])
            cond = pick(r, f'{a} == {r.randrange(4)}', f'{a} % 2 == {r.randrange(2)}', f'{a} > {r.randrange(3)}', f'{a} < {w}')
            word = pick(r, 'continue', 'continue', 'break')
            outer = [l for l in loops[:-1] if l[0]]
            jump = f'{word} {outer[0][0]}' if outer and r.random() < .7 else word
            inner = ([pick(r, f'{v}++', f'{v} = {w}')] if r.random() < .4 else []) + [jump]
            if budget[1] and r.random() < .8: inner.append('z += 1')  # dead, and z is assigned nowhere else
            elif r.random() < .2: inner.append(f'{w} += 1')
            out += [f'if {cond} {{'] + ['\t' + x for x in inner] + ['}']
            if r.random() < .25: out[-1:] = ['} else {', f'\t{pick(r, v, w)}++', '}']
        elif k < .97 and depth < 2 and budget[0] > 0:
            out += loop(r, depth, scope, loops, budget)
        else: out.append(f'assert @{len(scope)}')
    if loops and depth and r.random() < .15: out += [pick(r, 'continue', 'break'), f'{r.choice(scope)} += 1']
    return out

def loop(r, depth, scope, loops, budget):
    budget[0] -= 1
    label = 'l' if depth == 0 and budget[0] > 0 and r.random() < .7 else None
    n, i = r.randrange(1, 5), 'ij'[depth]
    if r.random() < .75: head, own = f'for {i} := 0; {i} < {n}; {i}++ {{', i
    else: head, own = f'for {scope[0]} < {n} {{', None
    inside = ['\t' + x for x in body(r, depth + 1, scope, loops + [(label, depth, own)], budget)]
    if own is None: inside.append(f'\t{scope[0]}++')
    return ([f'{label}:'] if label else []) + ['invariant @'] + [head] + inside + ['}']

class Trace(Run):
    """A plain run, noting the states at each loop head and assertion."""
    def __init__(self): super().__init__(True); self.seen, self.fuel = {}, 4000
    def check(self, e, names, states, line, kind):
        self.seen.setdefault(line, set()).update(tuple(zip(names, s)) for s in states)
        return states
    def loop(self, st, names, states):
        _, _, number, invariants, init, cond, post, inner = st
        depth, names, out = len(names), list(names), {}
        if init:
            states = {s + (self.fn(init[3], names)(s),) for s in states}; names.append(init[2])
        f, seen = self.fn(cond, names), set()
        while states - seen:
            self.fuel -= 1
            if self.fuel < 0 or any(abs(v) > 40 for s in states for v in s): raise Unsupported('runs too far')
            seen |= states
            self.check(None, names, states, invariants[0][0], '')
            out.setdefault('next', set()).update(s[:depth] for s in states if not f(s))
            again = set()
            for o, ss in self.block(inner, names, {s for s in states if f(s)}).items():
                if o in ('next', ('continue', number)): again |= ss
                else: out.setdefault('next' if o == ('break', number) else o, set()).update(s[:depth] for s in ss)
            states = self.block([post], names, again)['next'] if post and again else again
        return out

def facts(states, wide):
    """Conditions true in all of states: a bound per name, then relations."""
    rows = [dict(s) for s in states]
    names = list(rows[0])
    bounds = [f'{min(x[v] for x in rows)} <= {v} && {v} <= {max(x[v] for x in rows)}' for v in names]
    rel = []
    for a in names:
        for b in names:
            if a < b:
                d = {x[a] - x[b] for x in rows}
                if len(d) == 1: rel.append(f'{a} == {b}' + (f' + {min(d)}' if min(d) > 0 else f' - {-min(d)}' if min(d) < 0 else ''))
                elif len(d) < 4: rel.append(f'{a} - {b} <= {max(d)} && {b} - {a} <= {-min(d)}')
            if a != b:
                for q in (0, 1):
                    part = [x for x in rows if rem(x[b], 2) == q]
                    d = {x[a] - quo(x[b], 2) for x in part}
                    if part and len(d) == 1 and len({x[a] for x in rows}) > 1: rel.append(f'{b} % 2 == {q} ==> {a} == {b} / 2' + (f' + {min(d)}' if min(d) > 0 else f' - {-min(d)}' if min(d) < 0 else ''))
                for c in sorted({x[b] for x in rows})[:3]:
                    d = {x[a] for x in rows if x[b] == c}
                    if len(d) == 1 and len(rows) > 1: rel.append(f'{b} == {c} ==> {a} == {min(d)}')
    return bounds, rel

def program(r):
    params = ['n'] if r.random() < .4 else []
    scope = ['x', 'y'][:pick(r, 1, 2, 2)]
    top = [f'var {v} int = {r.randrange(-3, 3)}' if not params or r.random() < .7 else f'var {v} int = n' for v in scope]
    dead = r.random() < .3
    if dead: top.append(f'var z int = {r.randrange(4)}')
    lines = ['package pkg', ''] + (['requires 0 <= n && n <= 3'] if params else []) + ['ensures res == 0', f'func f({"n int" if params else ""}) (res int) {{']
    crossing = r.random() < .6
    while True:
        looped = loop(r, 0, scope, [], [pick(r, 1, 2, 2), dead])
        labelled = any(re.search(r'(continue|break) l\b', x) for x in looped)
        if labelled >= crossing and any('z += 1' in x for x in looped) >= dead: break
    inner = top + looped + (['assert @'] if dead or r.random() < .8 else []) + ['res = ' + r.choice(scope)]
    lines += ['\t' + x for x in inner] + ['}']
    text = '\n'.join(lines)
    if 'l:' in text and not re.search(r'(continue|break) l\b', text): text = re.sub(r'\n\tl:', '', text)
    probe = re.sub(r'@\d*', 'true', text)
    fn, = Parser(probe).program()
    t = Trace(); names = fn['params'] + fn['results']
    start = {(v, 0) for v in range(4)} if params else {(0,)}
    end = t.block(fn['body'], names, start).get('next', set())
    if not end: raise Unsupported('never returns')
    out = []
    for number, line in enumerate(text.split('\n'), 1):
        m = re.match(r'(\t*)(invariant|assert) @', line)
        if not m:
            if line.startswith('ensures'):
                _, rel = facts({tuple(zip(names, s)) for s in end}, False)
                vals = sorted({s[-1] for s in end})
                line = 'ensures ' + (r.choice(rel) if rel and r.random() < .5 else f'{vals[0]} <= res && res <= {vals[-1]}')
                if r.random() < .15: line = f'ensures res == {vals[0]}'
            out.append(line); continue
        states = t.seen.get(number)
        if not states:
            out.append(m[1] + m[2] + ' ' + pick(r, 'true', 'false', f'{scope[0]} == 0')); continue
        bounds, rel = facts(states, True)
        if dead and m[2] == 'invariant':  # the invariants leave z out, so what is known of it rests on the rule
            bounds, rel = [b for b in bounds if ' z ' not in b], [x for x in rel if not re.search(r'\bz\b', x)]
        r.shuffle(rel)
        chosen = [b for b in bounds if not b.split()[2] == 'res'] if m[2] == 'invariant' else []
        if dead and m[2] == 'assert' and number > text.count('\n') - 4:
            out.append(m[1] + f'assert z == {dict(next(iter(states)))["z"]}'); continue
        chosen += rel[:pick(r, 0, 1, 2, 3) if m[2] == 'invariant' else 1] or ([] if m[2] == 'invariant' else [r.choice(bounds)])
        if r.random() < .22:
            k = r.randrange(len(chosen))
            chosen[k] = re.sub(r'\d+(?!.*\d)', lambda d: str(int(d[0]) + pick(r, 1, -1, 1)) if int(d[0]) else '1', chosen[k])
        elif len(chosen) > 1 and r.random() < .15: chosen.pop()
        out += [m[1] + m[2] + ' ' + c for c in chosen]
    return '\n'.join(out) + '\n'

def features(fn):
    """What makes a program a useful trap."""
    found = set()
    def walk(stmts, inside):
        for i, st in enumerate(stmts):
            if st[0] in ('break', 'continue'):
                found.add(st[0] + (' out of an inner loop' if inside[-1] != st[2] else ''))
                if any(x[0] == 'set' for x in stmts[i + 1:]): found.add('assignment after a jump')
            elif st[0] == 'if': walk(st[3], inside); walk(st[4], inside)
            elif st[0] == 'for':
                if len(inside) > 1: found.add('nested loop')
                walk(st[7], inside + [st[2]])
    walk(fn['body'], [0])
    return sorted(found)

def depends(fn, points):
    """Rules whose usual mistakes would change the outcome of this program."""
    global paths, quo
    out, right, exactly = [], paths, quo
    def falls_through(stmts):
        return right([st for st in stmts if st[0] not in ('break', 'continue')]) | right(stmts)
    for name in ('needs: code after a jump is dead', 'needs: division truncates'):
        try:
            if 'dead' in name: paths = falls_through
            else: quo = lambda a, b: a // b
            if sorted(execute(fn, True).points) != points: out.append(name)
        except (Unsupported, KeyError): pass
        finally: paths, quo = right, exactly
    return out

def generate(seed):
    r, kept, counts, seen = random.Random(seed), [], {}, set()
    quota = {'proved': 100, 'assert_error': 40, 'invariant_establishment_error': 20, 'invariant_preservation_error': 60, 'postcondition_error': 25}
    while any(counts.get(k, 0) < n for k, n in quota.items()):
        try:
            text = program(r)
            fn, = Parser(text).program()
            have = features(fn)
            if not have or text in seen: continue
            verdict, points, exact = decide(fn)
        except (Unsupported, MemoryError): continue
        if not exact: continue
        k = points[0][1].split(':')[0] if points else verdict
        # Of each kind at least half jump out of an inner loop, and a third of
        # those that pass depend on a rule that is easy to get wrong.
        plain = not any('inner' in h for h in have)
        if counts.get(k, 0) >= quota[k] or plain and counts.get(k + '-plain', 0) >= quota[k] // 2: continue
        rule = depends(fn, points)
        if verdict == 'proved' and not rule and counts.get('easy', 0) >= quota[k] * 2 // 3: continue
        if verdict == 'proved' and not rule: counts['easy'] = counts.get('easy', 0) + 1
        if plain: counts[k + '-plain'] = counts.get(k + '-plain', 0) + 1
        have = have + rule
        counts[k] = counts.get(k, 0) + 1; seen.add(text)
        kept.append({'source': text, 'verdict': verdict, 'points': points, 'features': have})
    json.dump({'programs': kept}, sys.stdout, indent=1); print()

if __name__ == '__main__':
    if sys.argv[1] == 'check': check(sys.argv[2])
    else: generate(int(sys.argv[2]) if len(sys.argv) > 2 else 20261222)
