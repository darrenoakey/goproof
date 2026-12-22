"""Independent oracle for control flow inside a package: if, for with a literal bound, break and continue, around a
package constant and a package call with a contract. It shares no code with the verifier.

The generated family is a loop `for i := 0; i < B; i++` with a literal B, or `for true`, without an invariant, with
if/else, break and continue, assignments of linear arithmetic over int, one call `step` whose contract is
`ensures r == n + STEP` with a literal STEP, and one assertion after the loop.

The oracle gives Gobra's verdict, not that of running the program. Gobra checks a loop from any state that its
invariants allow and forgets every variable that the loop assigns (ControlEncoding.scala: a Viper while). Without an
invariant nothing is known of r after the loop, unless the only way out is a break under a condition on r. So most
programs here are refuted, also some whose assertion holds whenever they are run.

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

def states(meta):
    """Pairs (x, r) of the argument and of r where the assertion is checked, enough to decide it for all of them.

    Every loop here assigns r, so r is arbitrary at the loop head. The counted loops are left when i < B is false, which
    says nothing of r. `for true` is left only by its break, where r is STOP. x is always arbitrary.

    The assertion compares r with a literal or with x plus a literal, all within 60 of 0. With r arbitrary, r from -70
    to 70 takes every side of every such comparison for one x near 0, and shifting x and r together changes nothing.
    With r fixed, x from -80 to 80 does.
    """
    if meta['kind'] == 'forever':
        return [(x, meta['stop']) for x in range(-80, 81)]
    return [(x, r) for x in (-1, 0, 1) for r in range(-70, 71)]

def decide_one(meta):
    """('proved', None) when the assertion holds in every state; else ('refuted', the least x of the states that falsify it)."""
    pred = meta['pred'].replace('STEP', str(meta['step'])).replace('START', str(meta['start'])).replace('STOP', str(meta['stop']))
    code = compile(pred, 'assertion', 'eval')
    failing = [x for x, r in states(meta) if not eval(code, {'__builtins__': {}}, {'x': x, 'r': r})]
    return ('refuted', min(failing)) if failing else ('proved', None)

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
