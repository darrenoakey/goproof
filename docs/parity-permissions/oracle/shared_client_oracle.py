"""Independent oracle for callers that pass slices of shared arrays.

Shares no code with the verifier. Lengths and indices in these programs are
constants, so each one has a single symbolic execution and is decided exactly.
A cell holds an integer linear form over the caller's parameter m and over one
fresh name for each value a call leaves unknown. The first failure is recorded.

`bad` has a false postcondition that some implementation could keep, so its
callers can only be `unknown` or refuted, never proved.

Usage: python3 -I shared_client_oracle.py [SEED] > shared_client_oracle.json
"""
import json, random, sys
from math import gcd

ALL = 'forall k int :: 0 <= k && k < len(s) ==> '
ACC_IN, ACC_OUT = f'requires {ALL}acc(&s[k])', f'ensures {ALL}acc(&s[k])'
LOOP = ['\tinvariant 0 <= i && i <= len(s)', f'\tinvariant {ALL}acc(&s[k])',
        '\tinvariant forall k int :: i <= k && k < len(s) ==> s[k] == old(s[k])',
        '\tinvariant forall k int :: 0 <= k && k < i ==> s[k] == old(s[k]) + n',
        '\tfor i := 0; i < len(s); i += 1 {', '\t\ts[i] = s[i] + n', '\t}']
CALLEES = {
    'incr': ([ACC_IN, ACC_OUT, f'ensures {ALL}s[k] == old(s[k]) + n'], LOOP),
    'look': ([ACC_IN, ACC_OUT, f'ensures {ALL}s[k] == old(s[k])'], []),
    'touch': ([ACC_IN, ACC_OUT], []),
    'take': ([ACC_IN], []),
    'need': ([ACC_IN, f'requires {ALL}s[k] == n', ACC_OUT, f'ensures {ALL}s[k] == n'], []),
    'bad': ([ACC_IN, ACC_OUT, f'ensures {ALL}s[k] == old(s[k]) + n + 1'], []),
}

def minus(a, b):
    out = dict(a)
    for k, c in b.items():
        out[k] = out.get(k, 0) - c
    return {k: c for k, c in out.items() if c}

def can_be_zero(d):
    g = 0
    for k, c in d.items():
        g = gcd(g, c) if k else g
    return d.get('', 0) % g == 0 if g else not d.get('', 0)

def can_be_nonzero(d):
    return bool(d)

class Failed(Exception):
    pass

def cut(r, size):
    lo, hi = sorted((r.randrange(size + 1), r.randrange(size + 1)))
    text = r.choice([f'[{lo}:{hi}]'] * 2 + ([f'[{lo}:]'] if hi == size else []) + ([f'[:{hi}]'] if lo == 0 else []))
    return lo, hi, text

def program(r):
    arrays = {'a': r.randrange(2, 5)}
    if r.random() < .35:
        arrays['b'] = r.randrange(1, 4)
    names, lines, functions, at = [], ['package pkg', ''], {}, {}
    body, fresh, state, held, failure, blocked = [], 0, {}, {}, None, False
    for n, size in arrays.items():
        vals = [r.randrange(5) for _ in range(size)]
        body.append(f'{n}@ := [{size}]int{{{", ".join(map(str, vals))}}}')
        for i, v in enumerate(vals):
            state[n, i], held[n, i] = ({'': v} if v else {}), True
    steps = []
    for _ in range(r.randrange(2, 6)):
        n = r.choice(list(arrays))
        size, k = arrays[n], r.random()
        if k < .5:
            f = r.choice(['incr', 'incr', 'look', 'touch', 'take', 'need', 'bad'])
            lo, hi, text = cut(r, size)
            arg = r.choice([('m', {'m': 1})] + [(str(c), {'': c} if c else {}) for c in range(4)])
            if f == 'need' and r.random() < .7 and lo < hi and set(state[n, lo]) <= {''}:
                arg = (str(state[n, lo].get('', 0)), state[n, lo])
            steps.append(('call', f, n, lo, hi, arg))
            body.append(f'{f}({n}{text}, {arg[0]})')
            if f not in names:
                names.append(f)
        elif k < .6:
            i, c = r.randrange(size), r.randrange(5)
            steps.append(('store', n, i, {'': c} if c else {}))
            body.append(f'{n}[{i}] = {c}')
        else:
            parts, texts = [], []
            for _ in range(r.choice([1, 1, 2])):
                i, kind = r.randrange(size), r.random()
                now = state[n, i]
                if kind < .2:
                    parts.append(('acc', n, i))
                    texts.append(f'acc(&{n}[{i}])')
                elif kind < .45:
                    lo = r.randrange(i + 1)
                    j = r.randrange(size) if r.random() < .4 else i
                    op = r.choice(['==', '==', '!='])
                    parts.append(('rel', [(n, i), (n, j)], op, (n, j)))
                    texts.append(f'{n}[{lo}:][{i - lo}] {op} {n}[{j}]')
                elif kind < .6:
                    vals = [state[n, x].get('', 0) if set(state[n, x]) <= {''} and state[n, x].get('', 0) >= 0 else r.randrange(5) for x in range(size)]
                    if r.random() < .2:
                        vals[r.randrange(size)] += 1
                    parts.append(('all', n, vals))
                    texts.append(f'{n} == [{size}]int{{{", ".join(map(str, vals))}}}')
                else:
                    c = now.get('', 0) if r.random() < .75 and now.get('', 0) >= 0 else r.randrange(6)
                    m = now.get('m', 0) == 1 and r.random() < .9
                    op = r.choice(['==', '==', '==', '!='])
                    rhs = {**({'': c} if c else {}), **({'m': 1} if m else {})}
                    parts.append(('rel', [(n, i)], op, rhs))
                    texts.append(f'{n}[{i}] {op} ' + (f'm + {c}' if m else str(c)))
            steps.append(('assert', parts))
            body.append('assert ' + ' && '.join(texts))
        if failure:
            continue
        st, line = steps[-1], len(body)
        try:
            if st[0] == 'store':
                if not held[st[1], st[2]]:
                    raise Failed('assignment_error:permission_error')
                state[st[1], st[2]] = st[3]
            elif st[0] == 'assert':
                demanded = set()
                for p in st[1]:
                    cells = [(p[1], p[2])] if p[0] == 'acc' else p[1] if p[0] == 'rel' else [(p[1], x) for x in range(arrays[p[1]])]
                    if not all(held[c] for c in cells) or p[0] == 'acc' and cells[0] in demanded:
                        raise Failed('assert_error:permission_error')
                    if p[0] == 'acc':
                        demanded.add(cells[0])
                        continue
                    if p[0] == 'all':
                        wrong = any(can_be_nonzero(minus(state[p[1], x], {'': v} if v else {})) for x, v in enumerate(p[2]))
                    else:
                        d = minus(state[p[1][0]], state[p[3]] if isinstance(p[3], tuple) else p[3])
                        wrong = can_be_nonzero(d) if p[2] == '==' else can_be_zero(d)
                    if wrong:
                        raise Failed('assert_error:assertion_error')
            else:
                _, f, n, lo, hi, (_, arg) = st
                cells = [(n, x) for x in range(lo, hi)]
                if not all(held[c] for c in cells):
                    raise Failed('precondition_error:permission_error')
                if f == 'need' and any(can_be_nonzero(minus(state[c], arg)) for c in cells):
                    raise Failed('precondition_error:assertion_error')
                blocked = blocked or f == 'bad'
                for c in cells:
                    if f in ('incr', 'bad'):
                        state[c] = minus(minus(state[c], {}), {k: -v for k, v in arg.items()})
                        if f == 'bad':
                            state[c] = minus(state[c], {'': -1})
                    elif f == 'need':
                        state[c] = dict(arg)
                    elif f != 'look':
                        fresh += 1
                        state[c] = {f'u{fresh}': 1}
                    held[c] = f != 'take'
        except Failed as e:
            failure = line, str(e)
    for f in names:
        clauses, code = CALLEES[f]
        first = len(lines) + 1
        lines += clauses + [f'func {f}(s []int, n int) {{'] + code + ['}', '']
        functions[f] = {'verdict': 'proved'} if f != 'bad' else {'verdict': 'counterexample', 'line': first + 2, 'kind': 'postcondition_error:assertion_error'}
    lines.append('func g(m int) {')
    start = len(lines)
    lines += ['\t' + b for b in body] + ['}']
    if failure:
        functions['g'] = {'verdict': 'counterexample', 'line': start + failure[0], 'kind': failure[1]}
    else:
        functions['g'] = {'verdict': 'unknown' if blocked else 'proved'}
    return {'source': '\n'.join(lines) + '\n', 'functions': functions}

def main():
    r = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 20261222)
    quota = {'proved': 45, 'unknown': 25, 'assert_error:assertion_error': 25, 'assert_error:permission_error': 15,
             'precondition_error:permission_error': 15, 'precondition_error:assertion_error': 15, 'assignment_error:permission_error': 10}
    counts, kept, seen = {}, [], set()
    while any(counts.get(k, 0) < n for k, n in quota.items()):
        p = program(r)
        k = p['functions']['g'].get('kind', p['functions']['g']['verdict'])
        if p['source'] in seen or counts.get(k, 0) >= quota[k]:
            continue
        seen.add(p['source'])
        counts[k] = counts.get(k, 0) + 1
        kept.append(p)
    json.dump({'programs': kept}, sys.stdout, indent=1)
    print()

if __name__ == '__main__':
    main()
