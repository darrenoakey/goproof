"""Independent oracle for control flow inside a package: if, for with a literal bound, break and continue, around a
package constant and a package call with a contract. It shares no code with the verifier.

The generated family is exactly the family the verifier's jump lane decides by enumerating paths: a loop `for i := 0;
i < B; i++` with a literal B, no invariant and no measure, if/else, break and continue, assignments of linear
arithmetic over int, one call `step` whose contract is `ensures r == n + STEP` with a literal STEP, and one assertion.
Over this family a loop is bounded unrolling, so the oracle evaluates each program exactly: it executes it for every
argument in a range that contains every branch point, which decides the assertion for every argument.

Each program also has a single-file twin, with STEP a constant of the package itself. Both must decide alike.

Usage: control_oracle.py generate PROGRAMS [SEED]
       control_oracle.py decide PROGRAMS DECISIONS     (also writes DECISIONS.receipt, by ../RECEIPTS.md)
"""
import hashlib, json, os, pathlib, random, sys

KINDS = ['count', 'sum', 'break', 'stop', 'forever', 'continue', 'ifsum']

def program(r):
    """(package files, single-file twin, what was generated)"""
    c = r.choice([x for x in range(-3, 8) if x != 0])  # STEP
    n = r.randrange(0, 5)                               # the literal bound of the loop
    start = r.randrange(-3, 4)                          # START: what r is compared with inside the loop
    kind = r.choice(KINDS)
    stop = start + c  # STOP: one step past START, so the loop stops after exactly one step from START
    pred = r.choice(['r == x', 'r == x + STEP * %d' % n, 'r == x - STEP * %d' % n, 'r >= x', 'r <= x',
                     'r == START', 'r != START', 'r == x + STEP', 'r == x + STEP * 2 * %d' % n])
    if kind in ('stop', 'forever'):
        # STOP is where the loop breaks: the assertion is decided on the path that breaks, not only on those that run on
        pred = r.choice([pred, 'r != STOP', 'r == STOP'])
    lib = f'package lib\n\nconst STEP = {c}\n\nensures r == n + {c}\nfunc step(n int) (r int) {{\n\tr = n + {c}\n}}\n'
    loop = {'count':    '\tfor i := 0; i < %d; i++ {\n\t\tr = step(r)\n\t}\n',
            'sum':      '\tfor i := 0; i < %d; i++ {\n\t\tr = r + STEP\n\t}\n',
            'break':    '\tfor i := 0; i < %d; i++ {\n\t\tif r > 100 {\n\t\t\tbreak\n\t\t}\n\t\tr = step(r)\n\t}\n',
            'stop':      '\tfor i := 0; i < %d; i++ {\n\t\tif r == STOP {\n\t\t\tbreak\n\t\t}\n\t\tr = r + STEP\n\t}\n',
            # a loop only a break leaves: there, a break that behaved as a continue would never reach the assertion
            'forever':   '\tfor true {\n\t\tif r == STOP {\n\t\t\tbreak\n\t\t}\n\t\tr = r + STEP\n\t}\n',
            'continue': '\tfor i := 0; i < %d; i++ {\n\t\tif r == START {\n\t\t\tcontinue\n\t\t}\n\t\tr = r + STEP\n\t}\n',
            'ifsum':    '\tfor i := 0; i < %d; i++ {\n\t\tif r < START {\n\t\t\tr = step(r)\n\t\t} else {\n\t\t\tr = r - STEP\n\t\t}\n\t}\n'}[kind]
    if '%d' in loop:
        loop = loop % n
    # STEP and step are used by their names, so the import is unqualified. STOP is a constant of the package itself.
    main = 'package main\n\nimport . "lib"\n\n' + f'const START = {start}\nconst STOP = {stop}\n\nfunc f(x int) (r int) {{\n\tr = x\n' + loop + f'\tassert {pred}\n' + '}\n'
    twin = main.replace('import . "lib"\n\n', '').replace(f'const START = {start}', f'const START = {start}\nconst STEP = {c}')
    twin += f'\nensures r == n + {c}\nfunc step(n int) (r int) {{\n\tr = n + {c}\n}}\n'
    return {'lib.gobra': lib, 'main.gobra': main}, twin, {'kind': kind, 'step': c, 'n': n, 'start': start, 'stop': stop, 'pred': pred}

def run(meta, x):
    """r after the loop for argument x, or None when no path leaves the loop: the program executed exactly, unrolled.
    r is always x plus a constant. The forever loop ends only at its break; a round entered with an r an earlier round
    had never ends, since nothing else changes."""
    r, start, step, n = x, meta['start'], meta['step'], meta['n']
    if meta['kind'] == 'forever':
        seen = set()
        while True:
            if r == meta['stop']:
                return r
            if r in seen:
                return None
            seen.add(r)
            r += step
    for _ in range(n):
        if meta['kind'] == 'break' and r > 100:
            break
        if meta['kind'] == 'continue' and r == start:
            continue
        if meta['kind'] == 'stop' and r == meta['start'] + meta['step']:
            break
        if meta['kind'] == 'ifsum' and not r < start:
            r -= step
        else:
            r += step
    return r

def truth(meta, x):
    """Whether the assertion holds for argument x; None when no path leaves the loop, so it is never checked."""
    r = run(meta, x)
    if r is None:
        return None
    pred = meta['pred'].replace('STEP', str(meta['step'])).replace('START', str(meta['start'])).replace('STOP', str(meta['stop']))
    return eval(pred, {'__builtins__': {}}, {'x': x, 'r': r})

def decide_one(meta):
    """('proved', None) when the assertion holds for every argument; else ('refuted', the least argument that falsifies it).

    Exact: r is always x plus a constant within 3 + 7*4 = 31 of 0, every branch compares it with a literal (START, or
    100), so each branch splits the arguments at one point of [-31, 131], and between two neighbouring points the truth
    of the assertion, a comparison of x plus a constant with a literal or with x plus another constant, cannot change.
    The truth at every integer of [-60, 140] and at both ends therefore decides every argument.
    """
    checked = [t for x in range(-61, 142) if (t := truth(meta, x)) is not None]
    if all(checked):
        return 'proved', None
    return 'refuted', min(x for x in range(-61, 142) if truth(meta, x) is False)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def canonical(value):
    """The bytes a digest of a JSON value is taken of: sorted keys, no spaces. The consumer computes the same in Go."""
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()

def sync_dir(d):
    fd = os.open(d, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def replace(path, value):
    """Write value as JSON to path, whole or not at all, and return the bytes."""
    data = (json.dumps(value, indent=1) + '\n').encode()
    tmp = path.with_name(path.name + '.tmp')
    with open(tmp, 'wb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    sync_dir(path.parent)
    return data

def generate(programs, seed):
    r, seen, kept = random.Random(seed), set(), []
    while len(kept) < 75:
        files, twin, meta = program(r)
        key = json.dumps([files, twin], sort_keys=True)
        if key in seen:
            continue
        seen.add(key)
        kept.append({'files': files, 'twin': twin, 'meta': meta})
    replace(programs, {'programs': kept})

def decide(programs, bundle):
    """Withdraw the old receipt, decide every program, replace the bundle, and write the new receipt last."""
    receipt = bundle.with_name(bundle.name + '.receipt')
    receipt.unlink(missing_ok=True)
    sync_dir(bundle.parent)
    decider = sha(pathlib.Path(__file__).read_bytes())
    inputs, decisions = [], []
    for i, p in enumerate(json.loads(programs.read_bytes())['programs']):
        label, digest = str(i), sha(canonical(p))
        status, x = decide_one(p['meta'])
        inputs.append({'label': label, 'sha256': digest})
        decisions.append({'label': label, 'input_sha256': digest, 'status': status, 'witness': x})
    data = replace(bundle, {'decisions': decisions})
    replace(receipt, {'inputs': inputs, 'input_count': len(inputs), 'options_sha256': sha(canonical({})),
                      'decider_sha256': decider, 'decision_count': len(decisions), 'bundle_sha256': sha(data)})

if __name__ == '__main__':
    command, args = sys.argv[1], sys.argv[2:]
    if command == 'generate' and len(args) in (1, 2):
        generate(pathlib.Path(args[0]), int(args[1]) if len(args) == 2 else 20261222)
    elif command == 'decide' and len(args) == 2:
        decide(pathlib.Path(args[0]), pathlib.Path(args[1]))
    else:
        sys.exit(__doc__)
