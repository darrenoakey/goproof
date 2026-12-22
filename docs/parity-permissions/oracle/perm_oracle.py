"""Independent oracle for `perm` parameters and arithmetic.

Shares no code with the verifier. It generates small programs, decides each one
exactly over the rationals by Fourier-Motzkin elimination for every aliasing of
the pointers, and records the first failing line and its Gobra error id. It also
derives the expected outcome of every function in the two pinned fixtures from
their ExpectedOutput annotations alone.

Usage: python3 -I perm_oracle.py REFERENCE_DIR > oracle.json
"""
import json, pathlib, random, re, sys
from fractions import Fraction as F
from itertools import product

# ---- exact feasibility. A linear form is a dict: name -> coefficient, '' -> constant.
def lin(c=0, **v):
    return {'': F(c), **{k: F(x) for k, x in v.items()}}
def add(a, b, k=1):
    out = dict(a)
    for n, c in b.items():
        out[n] = out.get(n, F(0)) + k * c
    return out
def scale(a, k):
    return {n: c * k for n, c in a.items()}

def rel(a, op, b):
    """Constraint `a op b` as a list of alternatives, each a list of (form, strict) meaning form < 0 or <= 0."""
    d, e = add(a, b, -1), add(b, a, -1)
    return {'<': [[(d, True)]], '<=': [[(d, False)]], '>': [[(e, True)]], '>=': [[(e, False)]],
            '==': [[(d, False), (e, False)]], '!=': [[(d, True)], [(e, True)]]}[op]
NEGATED = {'<': '>=', '<=': '>', '>': '<=', '>=': '<', '==': '!=', '!=': '=='}

def solve(rows):
    names = {n for f, _ in rows for n, c in f.items() if n and c}
    for n in sorted(names):
        up, down, rest = [], [], []
        for f, s in rows:
            c = f.get(n, F(0))
            (up if c > 0 else down if c < 0 else rest).append((f, s))
        for (f, s), (g, t) in product(up, down):
            rest.append((add(scale(f, 1 / f[n]), scale(g, -1 / g[n])), s or t))
        rows = rest
    return all(f[''] < 0 if s else f[''] <= 0 for f, s in rows)
def feasible(facts):
    return any(solve([r for part in choice for r in part]) for choice in product(*facts))

# ---- programs. An amount is (text, form); its value follows Gobra's rule that
# `/` in a permission context is a fraction of two integers.
def amount(r, names, plain=False):
    pick = r.randrange(12)
    if names and pick < 5:
        n = r.choice(names)
        return [(n, lin(**{n: 1})), (f'perm({n})', lin(**{n: 1})), (f'{n}/2', lin(**{n: F(1, 2)})),
                (f'2 * {n}', lin(**{n: 2})), (f'{n} - 1/4', lin(F(-1, 4), **{n: 1})), (f'{n} + 1/8', lin(F(1, 8), **{n: 1})),
                (f'1 - {n}', lin(1, **{n: -1}))][r.randrange(7)]
    return [('1/2', lin(F(1, 2))), ('1/4', lin(F(1, 4))), ('3/4', lin(F(3, 4))), ('1/4 + 1/8', lin(F(3, 8))), ('perm(1/2)', lin(F(1, 2))),
            ('1', lin(1)), ('0', lin(0)), ('writePerm', lin(1)), ('noPerm', lin(0)), ('(1/2)/4', lin(0)), ('(3/2)/4', lin(F(1, 4))),
            ('int8(3)/int8(8)', lin(F(3, 8))), ('writePerm - 1/8', lin(F(7, 8))), ('perm(1/2 + 1/2)/2', lin(F(1, 2)))][r.randrange(14)]

def comparison(r, names):
    n = r.choice(names)
    a, b = (n, lin(**{n: 1})), amount(r, names)
    if r.random() < .2:
        m = r.choice(names)
        a = (f'{n} + {m}', add(lin(**{n: 1}), lin(**{m: 1})))
    op = r.choice(['<', '<=', '>', '>=', '==', '!=', '>', '<='])
    if r.random() < .2:
        flip = {'<': '>', '<=': '>=', '>': '<', '>=': '<=', '==': '==', '!=': '!='}
        return f'{b[0]} {flip[op]} {a[0]}', a[1], op, b[1]
    return f'{a[0]} {op} {b[0]}', a[1], op, b[1]

def program(r):
    ptrs = ['x', 'y'][:r.choice([1, 1, 2])]
    names = ['p', 'q'][:r.choice([1, 1, 1, 2])]
    pre, body, post = [], [], []
    if r.random() < .8:
        for n in names:
            pre.append(('pure', f'{n} > 0', lin(**{n: 1}), '>', lin(0)))
    for _ in range(r.randrange(3)):
        pre.append(('pure', *comparison(r, names)))
    for _ in range(r.randrange(1, 4)):
        pre.append(('acc', r.choice(ptrs), *amount(r, names)))
    if r.random() < .3:
        r.shuffle(pre)
    for _ in range(r.randrange(3)):
        k = r.randrange(3)
        body.append(('write', r.choice(ptrs)) if k == 0 else ('read', r.choice(ptrs)) if k == 1 else ('assert', *comparison(r, names)))
    for _ in range(r.randrange(1, 3)):
        post.append(('acc', r.choice(ptrs), *amount(r, names)) if r.random() < .75 else ('pure', *comparison(r, names)))
    lines = ['package main', '']
    def clause(kind, c):
        lines.append(f'{kind} {c[1]}' if c[0] == 'pure' else f'{kind} acc({c[1]}, {c[2]})')
        return len(lines)
    at_pre = [clause('requires', c) for c in pre]
    at_post = [clause('ensures', c) for c in post]
    lines.append('func g(' + ', '.join([f'{x} *int' for x in ptrs] + [f'ghost {n} perm' for n in names]) + ') {')
    at_body = []
    for i, c in enumerate(body):
        lines.append({'write': f'\t*{c[1]} = 1', 'read': f'\tm{i} := *{c[1]}', 'assert': f'\tassert {c[1]}'}[c[0]])
        at_body.append(len(lines))
    lines.append('}')

    failures, entry = [], False
    for alias in ([(0,), (1,)] if len(ptrs) == 1 else [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)]):
        cell, held, facts, step = dict(zip(ptrs, alias)), {}, [], 0
        def fail_if(bad, line, kind):
            nonlocal step
            step += 1
            if feasible(facts + [bad]):
                failures.append((step, line, kind))
        for c, line in zip(pre, at_pre):
            if c[0] == 'pure':
                facts.append(rel(c[2], c[3], c[4]))
                continue
            fail_if(rel(c[3], '<', lin(0)), line, 'contract_not_well_formed:negative_permission_error')
            facts.append(rel(c[3], '>=', lin(0)))
            at = cell[c[1]]
            held[at] = add(held.get(at, lin(0)), c[3])
            facts.append(rel(held[at], '<=', lin(1 if at else 0)))
        entry = entry or feasible(facts)
        for c, line in zip(body, at_body):
            if c[0] == 'assert':
                fail_if(rel(c[2], NEGATED[c[3]], c[4]), line, 'assert_error:assertion_error')
            else:
                have = held.get(cell[c[1]], lin(0))
                fail_if(rel(have, '<=', lin(0)) if c[0] == 'read' else rel(have, '<', lin(1)), line, 'assignment_error:permission_error')
        for c, line in zip(post, at_post):
            if c[0] == 'pure':
                fail_if(rel(c[2], NEGATED[c[3]], c[4]), line, 'postcondition_error:assertion_error')
                continue
            have = held.get(cell[c[1]], lin(0))
            fail_if(rel(c[3], '<', lin(0)), line, 'contract_not_well_formed:negative_permission_error')
            fail_if(rel(c[3], '>', have), line, 'postcondition_error:permission_error')
            held[cell[c[1]]] = add(have, c[3], -1)
    out = {'source': '\n'.join(lines) + '\n'}
    if not entry:
        return {**out, 'verdict': 'unknown'}
    if not failures:
        return {**out, 'verdict': 'proved'}
    _, line, kind = min(failures)
    return {**out, 'verdict': 'counterexample', 'line': line, 'kind': kind}

def annotated(path):
    """function -> proved, or [error id, line] from the annotation inside its contract or body."""
    out, pending, current = {}, None, None
    for i, text in enumerate(path.read_text().splitlines(), 1):
        if m := re.fullmatch(r'\s*//:: ExpectedOutput\((.*)\)\s*', text):
            assert pending is None
            pending = [m[1], i + 1]
        if m := re.match(r'(?:ghost pure )?func (\w+)\(', text):
            current = m[1]
            out[current], pending = pending or 'proved', None
        elif current and pending and text.startswith('\t'):
            assert out[current] == 'proved'
            out[current], pending = pending, None
        if text.startswith('}'):
            current = None
    assert pending is None
    return out

def main():
    r, kept, counts = random.Random(20261222), [], {}
    quota = {'proved': 150, 'unknown': 30, 'contract_not_well_formed:negative_permission_error': 60, 'assert_error:assertion_error': 40,
             'assignment_error:permission_error': 80, 'postcondition_error:permission_error': 80, 'postcondition_error:assertion_error': 30}
    seen = set()
    while any(counts.get(k, 0) < n for k, n in quota.items()):
        p = program(r)
        k = p.get('kind', p['verdict'])
        if p['source'] in seen or counts.get(k, 0) >= quota[k]:
            continue
        seen.add(p['source'])
        counts[k] = counts.get(k, 0) + 1
        kept.append(p)
    ref = pathlib.Path(sys.argv[1])
    json.dump({'fixtures': {n: annotated(ref / f'{n}.gobra') for n in ('perm-simple1', 'perm-fail1')}, 'programs': kept}, sys.stdout, indent=1)
    print()

if __name__ == '__main__':
    main()
