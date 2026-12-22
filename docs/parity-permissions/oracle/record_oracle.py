"""Independent oracle for struct permissions, shared struct variables and methods.

Shares no code with the verifier. It generates small programs, executes every
function symbolically for each aliasing of its pointer parameters, and records
the first failing line with its Gobra error id. Rules, from Gobra's desugaring
and Viper's semantics:

- the body works on copies of the parameters, contracts name the originals;
- `x@ := pair{..}` owns a fresh cell for ever, and `&x` is its address;
- a call gives permission away conjunct by conjunct, forgets a value only when
  no permission to it was kept, and then assumes the callee's ensures;
- `assert acc(..)` adds up over `&&` but takes nothing away.

Values are integer linear forms. Only == and != are used and every elimination
step has a unit pivot, so satisfiability over the integers is decided exactly.

Usage: python3 -I record_oracle.py REFERENCE_DIR > record_oracle.json
"""
import json, pathlib, random, re, sys
from fractions import Fraction as F

class Inexact(Exception):
    pass

def add(a, b, k=1):
    out = dict(a)
    for n, c in b.items():
        out[n] = out.get(n, 0) + k * c
    return {n: c for n, c in out.items() if c or n == ''}

def satisfiable(eqs, nes):
    """Can every form in eqs be 0 and every form in nes be nonzero?"""
    eqs, nes = list(eqs), list(nes)
    while eqs:
        f = eqs.pop()
        names = [n for n in f if n and f[n]]
        if not names:
            if f.get('', 0):
                return False
            continue
        unit = [n for n in names if abs(f[n]) == 1]
        if not unit:
            raise Inexact
        v = sorted(unit)[0]
        def without(g):
            return add(g, f, -g.get(v, 0) * f[v])
        eqs, nes = [without(g) for g in eqs], [without(g) for g in nes]
    return all(any(c for c in f.values()) for f in nes)

FIELDS = ('left', 'right')

def show(e):
    k = e[0]
    if k == 'c':
        return str(e[1])
    if k == 'n':
        return 'n'
    if k == 'f':
        return f'{e[1]}.{e[2]}'
    if k == 'old':
        return f'old({e[1]}.{e[2]})'
    return f'{show(e[1])} {k} {show(e[2])}'

def reads(e):
    if e[0] == 'f':
        return [(e[1], e[2])]
    return [r for x in e[1:] if isinstance(x, tuple) for r in reads(x)]

def value(e, ptr, n, now, old):
    k = e[0]
    if k == 'c':
        return {'': e[1]}
    if k == 'n':
        return n
    if k in ('f', 'old'):
        return (now if k == 'f' else old).get((ptr[e[1]], e[2]), {'': 0})
    return add(value(e[1], ptr, n, now, old), value(e[2], ptr, n, now, old), 1 if k == '+' else -1)

def conjunct_text(c):
    if c[0] == 'acc':
        amount = '' if c[3] == 1 else f', {c[3].numerator}/{c[3].denominator}'
        return f'acc(&{c[1]}.{c[2]}{amount})'
    if c[0] == 'same':
        return f'{c[1]} {c[3]} {c[2]}'
    return f'{show(c[1])} {c[2]} {show(c[3])}'

class Failed(Exception):
    pass

class Run:
    """One function under one aliasing."""
    def __init__(self, fn, cells):
        self.eqs, self.nes, self.fresh, self.next = [], [], 0, len(cells) + 1
        self.now, self.held = {}, {}
        self.ptr = dict(zip(fn['ptrs'], cells))
        self.n = {'n': 1, '': 0}
        for c in set(cells) - {0}:
            for f in FIELDS:
                self.now[c, f] = {f'e{c}{f}': 1, '': 0}
        self.old, self.formal = dict(self.now), dict(self.ptr)

    def possible(self, eq=(), ne=()):
        return satisfiable(self.eqs + list(eq), self.nes + list(ne))

    def relation(self, c, ptr, n, old):
        return add(value(c[1], ptr, n, self.now, old), value(c[3], ptr, n, self.now, old), -1)

    def assume(self, d, op):
        (self.eqs if op == '==' else self.nes).append(d)

    def need(self, d, op, at):
        if self.possible(ne=[d]) if op == '==' else self.possible(eq=[d]):
            raise Failed(at)
        self.assume(d, op)

    def permit(self, ok, at):
        if not ok and self.possible():
            raise Failed(at)
        if not ok:
            self.eqs.append({'': 1})

    def readable(self, e, at):
        for p, f in reads(e):
            self.permit(self.held.get((self.ptr[p], f), 0) > 0, at)

    def requires(self, clauses):
        for c in clauses:
            if c[0] == 'acc':
                loc = self.ptr[c[1]], c[2]
                self.held[loc] = self.held.get(loc, F(0)) + c[3]
                if loc[0] == 0 or self.held[loc] > 1:
                    return False
            else:
                self.assume(self.relation(c, self.ptr, self.n, self.old), c[2])
        return self.possible()

    def check(self, clauses, ptr, n, old, at, ids):
        """Separating conjunction, left to right. Returns what is left."""
        left = dict(self.held)
        for i, c in enumerate(clauses):
            if c[0] == 'acc':
                loc = ptr[c[1]], c[2]
                self.permit(loc[0] != 0 and left.get(loc, F(0)) >= c[3], (*at, i, ids + ':permission_error'))
                left[loc] = left.get(loc, F(0)) - c[3]
            elif c[0] == 'same':
                if (ptr[c[1].lstrip('&')] == ptr[c[2].lstrip('&')]) != (c[3] == '=='):
                    self.permit(False, (*at, i, ids + ':assertion_error'))
            else:
                if ids == 'assert_error':
                    self.readable(c[1], (*at, i - .5, ids + ':permission_error'))
                    self.readable(c[3], (*at, i - .5, ids + ':permission_error'))
                self.need(self.relation(c, ptr, n, old), c[2], (*at, i, ids + ':assertion_error'))
        return left

    def step(self, st, line, functions):
        k = st[0]
        if k == 'new':
            cell, self.next = self.next, self.next + 1
            self.ptr[st[1]] = cell
            for f, c in zip(FIELDS, st[3]):
                self.now[cell, f], self.held[cell, f] = {'': c}, F(1)
        elif k == 'alias':
            self.ptr[st[1]] = self.ptr[st[2].lstrip('&')]
        elif k == 'n':
            self.n = {'': st[1]}
        elif k == 'store':
            _, p, f, op, e = st
            loc, wrong = (self.ptr[p], f), 'assignment_error:permission_error'
            if op != '=':
                e = (op[0], ('f', p, f), e)
            self.readable(e, (0, line, 0, wrong))
            v = value(e, self.ptr, self.n, self.now, None)
            self.permit(self.held.get(loc, 0) == 1, (0, line, 1, wrong))
            self.now[loc] = v
        elif k == 'assert':
            self.check(st[1], self.ptr, self.n, None, (0, line), 'assert_error')
        else:
            _, name, args, e = st
            callee = functions[name]
            ptr = {f: self.ptr[a.lstrip('&')] for f, a in zip(callee['ptrs'], args)}
            n, before, had = value(e, self.ptr, self.n, self.now, None), dict(self.now), dict(self.held)
            self.held = self.check(callee['pre'], ptr, n, None, (0, line), 'precondition_error')
            for loc in had:
                if self.held[loc] == 0 and had[loc] > 0:
                    self.fresh += 1
                    self.now[loc] = {f'h{self.fresh}': 1, '': 0}
            for c in callee['post']:
                if c[0] == 'acc':
                    loc = ptr[c[1]], c[2]
                    self.held[loc] = self.held.get(loc, F(0)) + c[3]
                else:
                    self.assume(self.relation(c, ptr, n, before), c[2])

def layouts(k):
    out = [[]]
    for _ in range(k):
        out = [l + [c] for l in out for c in range(max(l, default=0) + 2)]
    return out

def decide(fn, functions, verdicts):
    failures, entered = [], False
    for cells in layouts(len(fn['ptrs'])):
        r = Run(fn, cells)
        if not r.requires(fn['pre']):
            continue
        entered = True
        try:
            for st, line in zip(fn['body'], fn['at_body']):
                r.step(st, line, functions)
            sub = 0
            left = dict(r.held)
            for c, line in zip(fn['post'], fn['at_post']):
                r.held = left
                left = r.check([c], r.formal, {'n': 1, '': 0}, r.old, (1, line), 'postcondition_error')
        except Failed as e:
            failures.append(e.args[0])
    if not entered:
        return {'verdict': 'unknown'}
    if failures:
        _, line, _, kind = min(failures)
        return {'verdict': 'counterexample', 'line': line, 'kind': kind}
    if any(verdicts[st[1]]['verdict'] != 'proved' for st in fn['body'] if st[0] == 'call'):
        return {'verdict': 'unknown'}
    return {'verdict': 'proved'}

# ---- generation
def expression(r, sources, allow_n=True):
    base = r.choice([('c', r.randrange(6))] + ([('n',)] if allow_n else []) + [('f', p, f) for p, f in sources] * 2)
    if r.random() < .35:
        base = (r.choice('+-'), base, r.choice([('c', r.randrange(1, 4))] + ([('n',)] if allow_n else [])))
    return base

def contract(r, ptrs):
    pre, post, owned = [], [], []
    for p in ptrs:
        for f in FIELDS:
            if r.random() < .75:
                a = r.choice([F(1)] * 5 + [F(1, 2)] * 2 + [F(1, 4)])
                pre.append(('acc', p, f, a))
                owned.append((p, f, a))
                if r.random() < .25:
                    pre.append(('rel', ('f', p, f), r.choice(['==', '==', '!=']), r.choice([('c', r.randrange(4)), ('n',)])))
    back = []
    for p, f, a in owned:
        if r.random() < .85:
            post.append(('acc', p, f, a if r.random() < .8 else a / 2))
            back.append((p, f))
    return pre, post, owned, back

def body(r, ptrs, owned, functions, client):
    out, ptrs, shared, tag = [], list(ptrs), [], set()
    if client:
        for name in ('p', 's', 't')[:r.choice([1, 2, 2, 3])]:
            kind = 'pointer' if name == 'p' and r.random() < .8 else 'shared'
            out.append(('new', name, kind, [r.randrange(4), r.randrange(4)]))
            (ptrs if kind == 'pointer' else shared).append(name)
        if r.random() < .5:
            src = r.choice(ptrs + ['&' + s for s in shared])
            out.append(('alias', 'q', src))
            ptrs.append('q')
    bases = ptrs + shared
    addresses = ptrs + ['&' + s for s in shared]
    if not bases:
        return out, tag
    for _ in range(r.randrange(1, 5)):
        k = r.random()
        src = [(p, f) for p in bases for f in FIELDS]
        if k < .40 and functions:
            name = r.choice(sorted(functions))
            args = [r.choice(addresses) for _ in functions[name]['ptrs']]
            out.append(('call', name, args, r.choice([('c', r.randrange(4)), ('n',)])))
        elif k < .62:
            p, f = r.choice(src)
            out.append(('store', p, f, r.choice(['=', '+=', '+=', '-=']), expression(r, src)))
        elif k < .72 and not client:
            out.append(('n', r.randrange(4)))
            tag.add('int parameter reassigned')
        elif k < .80 and not client and len(ptrs) > 1:
            a, b = r.sample(ptrs, 2)
            out.append(('alias=', a, b))
            tag.add('pointer parameter reassigned')
        else:
            cs = []
            for _ in range(r.choice([1, 1, 2, 3])):
                p, f = r.choice(src)
                if r.random() < .45:
                    cs.append(('acc', p, f, r.choice([F(1), F(1), F(1, 2), F(3, 4)])))
                elif r.random() < .15 and len(addresses) > 1:
                    a, b = r.sample(addresses, 2)
                    cs.append(('same', a, b, r.choice(['==', '!='])))
                else:
                    cs.append(('rel', ('f', p, f), r.choice(['==', '==', '==', '!=']), ('c?',)))
            out.append(('assert', cs))
    return out, tag

def render(form, ptrs):
    """A form over entry values and n as a contract expression, if short."""
    e = None
    for name, c in sorted(form.items(), reverse=True):
        if not name or not c:
            continue
        m = re.fullmatch(r'e(\d)(\w+)', name)
        if m and c == 1 and e is None:
            term = ('old', ptrs[int(m[1]) - 1], m[2])
        elif name == 'n' and abs(c) <= 2:
            for _ in range(abs(c)):
                e = ('n',) if e is None and c > 0 else ('+' if c > 0 else '-', e or ('c', 0), ('n',))
            continue
        else:
            return None
        e = term
    k = form.get('', 0)
    if e is None:
        return ('c', k) if k >= 0 else None
    return e if not k else ('+' if k > 0 else '-', e, ('c', abs(k)))

def settle(r, fn, functions, back):
    """Fill asserted constants and ensures, mostly with what really holds when nothing aliases."""
    run = Run(fn, list(range(1, len(fn['ptrs']) + 1)))
    alive = run.requires(fn['pre'])
    for st in fn['body']:
        if st[0] == 'assert':
            for i, c in enumerate(st[1]):
                if c[0] == 'rel':
                    v = value(c[1], run.ptr, run.n, run.now, None)
                    known = not any(x for n, x in v.items() if n) and v[''] >= 0
                    st[1][i] = (*c[:3], ('c', v['']) if known and r.random() < .75 else ('c', r.randrange(6)))
        if alive:
            try:
                run.step(st, 0, functions)
            except Failed:
                alive = False
    for p, f in back:
        if r.random() < .8:
            v = render(run.now[run.formal[p], f], fn['ptrs']) if r.random() < .8 else None
            known = {(c[1], c[2]) for c in fn['pre'] if c[0] == 'acc'}
            if v is None or any(x[0] == 'old' and (x[1], x[2]) not in known for x in (v, *(y for y in v if isinstance(y, tuple)), *(z for y in v if isinstance(y, tuple) for z in y if isinstance(z, tuple)))):
                v = r.choice([('n',), ('c', r.randrange(4)), ('old', p, f), ('+', ('old', p, f), ('n',))])
            fn['post'].append(('rel', ('f', p, f), '==', v))

def program(r):
    functions, order, lines, tags = {}, [], ['package main', '', 'type pair struct {', '\tleft, right int', '}'], set()
    for name in ['a', 'b'][:r.choice([1, 1, 2])] + ['g']:
        client = name == 'g' and r.random() < .75
        ptrs = [] if client else ['x', 'y'][:r.choice([1, 1, 2])]
        method = bool(ptrs) and r.random() < .6
        pre, post, owned, back = contract(r, ptrs)
        fn = {'ptrs': ptrs, 'pre': pre, 'post': post}
        steps, tag = body(r, ptrs, owned, functions, client)
        fn['body'] = [('alias', *st[1:]) if st[0] == 'alias=' else st for st in steps]
        plain = {id(st) for st, was in zip(fn['body'], steps) if was[0] == 'alias='}
        settle(r, fn, functions, back)
        if len(fn['post']) and r.random() < .15:
            fn['post'].pop()
        lines.append('')
        for c in pre:
            lines.append('requires ' + conjunct_text(c))
        fn['at_post'] = []
        for c in fn['post']:
            lines.append('ensures ' + conjunct_text(c))
            fn['at_post'].append(len(lines))
        params = ', '.join([f'{p} *pair' for p in ptrs[method:]] + ['n int'])
        lines.append(f'func (x *pair) {name}({params}) {{' if method else f'func {name}({params}) {{')
        fn['at_body'], fn['method'] = [], method
        for st in fn['body']:
            k = st[0]
            if k == 'new':
                lit = f'pair{{{st[3][0]}, {st[3][1]}}}'
                text = f'{st[1]} := &{lit}' if st[2] == 'pointer' else f'{st[1]}@ := {lit}'
            elif k == 'alias':
                text = f'{st[1]} {"=" if id(st) in plain else ":="} {st[2]}'
            elif k == 'n':
                text = f'n = {st[1]}'
            elif k == 'store':
                text = f'{st[1]}.{st[2]} {st[3]} {show(st[4])}'
            elif k == 'assert':
                text = 'assert ' + ' && '.join(map(conjunct_text, st[1]))
            else:
                args = list(st[2])
                recv = ''
                if functions[st[1]]['method']:
                    recv = args.pop(0)
                    recv = (f'({recv})' if recv[0] == '&' else recv) + '.'
                text = f'{recv}{st[1]}({", ".join(args + [show(st[3])])})'
            lines.append('\t' + text)
            fn['at_body'].append(len(lines))
        lines.append('}')
        source = '\n'.join(lines[fn['at_body'][0] - 1:]) if fn['at_body'] else ''
        for st in fn['body']:
            if st[0] in ('new', 'alias') and id(st) not in plain and len(re.findall(rf'\b{st[1]}\b', source)) < 2:
                return None  # Go rejects unused locals
        functions[name] = fn
        order.append(name)
        tags |= tag
    verdicts = {}
    for name in order:
        verdicts[name] = decide(functions[name], functions, verdicts)
    named = {('pair.' + n if functions[n]['method'] else n): verdicts[n] for n in order}
    return {'source': '\n'.join(lines) + '\n', 'functions': named, 'traps': sorted(tags)}, verdicts

def annotated(path):
    out, pending, current = {}, None, None
    for i, text in enumerate(path.read_text().splitlines(), 1):
        if m := re.fullmatch(r'\s*//:: ExpectedOutput\((.*)\)\s*', text):
            pending = {'verdict': 'counterexample', 'line': i + 1, 'kind': m[1]}
        elif m := re.match(r'func (?:\(\w+ \*(\w+)\) )?(\w+)\(', text):
            assert pending is None
            current = (m[1] + '.' if m[1] else '') + m[2]
            out[current] = {'verdict': 'proved'}
        elif pending:
            assert current and out[current]['verdict'] == 'proved'
            out[current], pending = pending, None
    assert pending is None
    return out

def main():
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 20261222
    r, kept, counts, seen, tries = random.Random(seed), [], {}, set(), 0
    quota = {'proved': 90, 'unknown': 25, 'assert_error:assertion_error': 40, 'assert_error:permission_error': 40,
             'assignment_error:permission_error': 30, 'precondition_error:permission_error': 30, 'precondition_error:assertion_error': 25,
             'postcondition_error:permission_error': 15, 'postcondition_error:assertion_error': 25}
    while any(counts.get(k, 0) < n for k, n in quota.items()):
        tries += 1
        try:
            made = program(r)
        except Inexact:
            continue
        if not made or made[0]['source'] in seen:
            continue
        p, v = made
        k = v['g'].get('kind', v['g']['verdict'])
        if counts.get(k, 0) >= quota[k]:
            continue
        seen.add(p['source'])
        counts[k] = counts.get(k, 0) + 1
        kept.append(p)
    ref = pathlib.Path(sys.argv[1])
    json.dump({'fixtures': {n: annotated(ref / f'{n}.gobra') for n in ('structs-simple3', 'tutorial-permissions')}, 'programs': kept}, sys.stdout, indent=1)
    print()
    print('tries', tries, file=sys.stderr)

if __name__ == '__main__':
    main()
