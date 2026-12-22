"""Independent oracle for control flow inside a package: if, for with a literal bound, break and continue, around a
package constant and a package call with a contract. It shares no code with the verifier.

The generated family is exactly the family the verifier's jump lane decides by enumerating paths: a loop `for i := 0;
i < B; i++` with a literal B, no invariant and no measure, if/else, break and continue, assignments of linear
arithmetic over int, one call `step` whose contract is `ensures r == n + STEP` with a literal STEP, and one assertion.
Over this family a loop is just bounded unrolling, so the oracle evaluates each program exactly, by executing the loop
for every value of the parameter it depends on: an assertion holds when it holds for every argument, and is refuted
when some argument falsifies it. That is the same thing Gobra checks, and the same thing the verifier decides.

Each program also has a single-file twin, with STEP a constant of the package itself. Both must decide alike.

Usage: control_oracle.py generate [SEED] > programs.json | decide programs.json > decisions.json
"""
import json, random, re, sys

def program(r):
    """(package files, single-file twin, what was generated)"""
    c = r.choice([x for x in range(-3, 8) if x != 0])  # STEP
    n = r.randrange(0, 5)                               # the literal bound of the loop
    start = r.randrange(-3, 4)                          # START: what r is compared with inside the loop
    kind = r.choice(['count', 'sum', 'break', 'continue', 'ifsum'])
    pred = r.choice(['r == x', 'r == x + STEP * %d' % n, 'r == x - STEP * %d' % n, 'r >= x', 'r <= x', 'r == START', 'r != START', 'r == x + STEP', 'r == x + STEP * 2 * %d' % n])
    lib = f'package lib\n\nconst STEP = {c}\n\nensures r == n + {c}\nfunc step(n int) (r int) {{\n\tr = n + {c}\n}}\n'
    loop = {'count':    '\tfor i := 0; i < %d; i++ {\n\t\tr = step(r)\n\t}\n',
            'sum':      '\tfor i := 0; i < %d; i++ {\n\t\tr = r + STEP\n\t}\n',
            'break':    '\tfor i := 0; i < %d; i++ {\n\t\tif r > 100 {\n\t\t\tbreak\n\t\t}\n\t\tr = step(r)\n\t}\n',
            'continue': '\tfor i := 0; i < %d; i++ {\n\t\tif r == START {\n\t\t\tcontinue\n\t\t}\n\t\tr = r + STEP\n\t}\n',
            'ifsum':    '\tfor i := 0; i < %d; i++ {\n\t\tif r < START {\n\t\t\tr = step(r)\n\t\t} else {\n\t\t\tr = r - STEP\n\t\t}\n\t}\n'}[kind] % n
    main = 'package main\n\nimport "lib"\n\n' + f'const START = {start}\n\nfunc f(x int) (r int) {{\n\tr = x\n' + loop + f'\tassert {pred}\n}}\n'
    twin = main.replace('import "lib"\n\n', '').replace(f'const START = {start}', f'const START = {start}\nconst STEP = {c}')
    twin += f'\nensures r == n + {c}\nfunc step(n int) (r int) {{\n\tr = n + {c}\n}}\n'
    return {'lib.gobra': lib, 'main.gobra': main}, twin, {'kind': kind, 'step': c, 'n': n, 'start': start, 'pred': pred}

def generate(seed):
    r, seen, kinds = random.Random(seed), set(), {}
    kept = []
    while len(kept) < 75:
        files, twin, meta = program(r)
        key = json.dumps([files, twin], sort_keys=True)
        if key in seen: continue
        seen.add(key)
        kept.append({'files': files, 'twin': twin, 'meta': meta})
        kinds[(meta['kind'], decide_one(meta)[0])] = kinds.get((meta['kind'], decide_one(meta)[0]), 0) + 1
    json.dump({'programs': kept}, sys.stdout, indent=1); print()

def run(meta, x):
    """r after the loop for argument x: the program executed exactly, unrolled. r is always x plus a constant."""
    r, start, step, n = x, meta['start'], meta['step'], meta['n']
    for _ in range(n):
        if meta['kind'] == 'break' and r > 100:
            break
        if meta['kind'] == 'continue' and r == start:
            continue
        if meta['kind'] == 'ifsum' and not r < start:
            r -= step
        else:
            r += step  # count: step(r); sum, ifsum's then-branch: the same addition; continue's body: the same
    return r

def truth(meta, x):
    """Whether the assertion holds for argument x."""
    return eval(meta['pred'].replace('STEP', str(meta['step'])).replace('START', str(meta['start'])), {'__builtins__': {}}, {'x': x, 'r': run(meta, x)})

def decide_one(meta):
    """('proved', None) when the assertion holds for every argument; else ('refuted', x) with the least x that falsifies it.

    Exact: every branch compares r, which is x plus a constant, with a literal, so each branch splits the arguments at
    one point; between two neighbouring points the truth of the assertion, a comparison of x plus a constant with a
    literal or with x plus another constant, cannot change. Every point lies in [-60, 140]: the constant is within
    3 + 7*4 = 31 of 0, or within it of 100. So the truth at every integer of that range, and at its two ends, decides.
    """
    falsifying = [x for x in range(-60, 141) if not truth(meta, x)]
    if not falsifying and truth(meta, -61) and truth(meta, 141):
        return 'proved', None
    # the first falsifying x, and the first after a gap, are both witnesses; the least one is reported
    return 'refuted', falsifying[0]

def decide(doc):
    out = {}
    for i, p in enumerate(doc['programs']):
        status, x = decide_one(p['meta'])
        out[str(i)] = {'f': {'status': status, 'witness': x}}
    json.dump(out, sys.stdout, indent=1); print()

if __name__ == '__main__':
    if sys.argv[1] == 'generate': generate(int(sys.argv[2]) if len(sys.argv) > 2 else 20261222)
    else: decide(json.load(sys.stdin))
