"""Black-box contract of `goproof-native raw`. Knows nothing of its source.

    contract.py generate DOCS > contract.json
    contract.py check BINARY DOCS [CONTRACT]

Expected outcomes of upstream files come from the pinned manifests, that is from
their ExpectedOutput annotations. The other cases are written out here.
In arguments {tmp} is a fresh directory that holds the case's files, {docs} is DOCS.
"""
import hashlib, json, pathlib, subprocess, sys, tempfile

SUITES = ['parity-fixtures', 'parity-expanded', 'parity-arrays', 'parity-permissions', 'parity-loops', 'parity-matched']
# Upstream accepts this file, but one of its functions has a requires that cannot hold.
IMPOSSIBLE = {'forall-simple2.gobra'}

def case(name, args, exit, verdict=None, errors=None, names=None, files=None, functions=None, options=None, report=True):
    c = {'name': name, 'args': args, 'exit': exit}
    for k, v in (('verdict', verdict), ('errors', errors), ('names', names), ('files', files), ('functions', functions), ('options', options)):
        if v is not None: c[k] = v
    if not report: c['no_report'] = True
    return c

def upstream(docs):
    for s in SUITES:
        for row in json.load(open(docs / s / 'manifest.json'))['cases']:
            ref = row.get('reference')
            if not ref: continue
            name, args = f"{s}/{row['path'].split('/')[-1]}", ['{docs}/' + f"{s}/{row['path']}"]
            flags = ref.get('flags', [])  # copied by the pins from the ##(..) line in the file
            if '--backend' in flags:
                yield case(name, args, 2, 'undecided', [], ['--backend'])
            elif row['path'].split('/')[-1] in IMPOSSIBLE:
                yield case(name, args, 2, 'undecided', [])
            else:
                diags = ref.get('diagnostics', [])
                yield case(name, args, 1 if diags else 0, 'refuted' if diags else 'proved', [{'kind': d['kind'], 'line': d['line']} for d in diags],
                           options={'overflow': '--overflow' in flags, 'int32': '--int32' in flags})

GOOD = 'package p\n\nrequires n >= 0\nensures r == n + 1\nfunc next(n int) (r int) {\n\tfor i := 0; i < 1; i++ {\n\t}\n\treturn n + 1\n}\n'
BAD = GOOD.replace('n + 1\nfunc', 'n + 2\nfunc')
BUMP = 'package p\n\nensures r == x + 1\nfunc bump(x int) (r int) {\n\treturn x + 1\n}\n'
CALLER = ('package p\n\ntype cell struct { val int }\n\nrequires acc(&x.val, _)\nensures acc(&x.val, _)\nfunc bad(x *cell) {\n\tx.val = 0\n}\n\n'
          'func main() {\n\tx := &cell{4}\n\tbad(x)\n\tassert x.val == 4\n}\n')

def written():
    f = '{tmp}/a.gobra'
    one = lambda name, text, exit, verdict=None, **k: case(name, k.pop('args', [f]), exit, verdict, files={'a.gobra': text}, **k)
    none = {'overflow': False, 'int32': False}
    yield one('proof', GOOD, 0, 'proved', errors=[], functions={'next': 'proved'}, options=none)
    yield one('proof with CRLF line ends', GOOD.replace('\n', '\r\n'), 0, 'proved', errors=[])
    yield case('proof of a file with a space in its name', ['{tmp}/my file.gobra'], 0, 'proved', files={'my file.gobra': GOOD})
    yield one('refuted postcondition', BAD, 1, 'refuted', errors=[{'kind': 'postcondition_error', 'line': 4}], functions={'next': 'refuted'})
    yield one('refuted callee and undecided caller', CALLER, 1, 'refuted', errors=[{'kind': 'assignment_error:permission_error', 'line': 8}], functions={'bad': 'refuted', 'main': 'undecided'})
    yield one('type error', 'package p\n\nfunc f(n int) {\n\tcontinue\n}\n', 1, 'refuted', errors=[{'kind': 'type_error', 'line': 4}])
    yield one('requires that cannot hold', 'package p\n\nrequires n < 0 && n > 0\nensures false\nfunc f(n int) {\n\tfor i := 0; i < n; i++ {\n\t}\n}\n', 2, 'undecided', errors=[], functions={'f': 'undecided'})
    yield one('no time to decide', GOOD, 2, 'undecided', args=['-solve-timeout', '1ns', f], errors=[])
    # options
    over = [{'kind': 'integer_overflow_error', 'line': 5}]
    yield one('integers are unbounded by default', BUMP, 0, 'proved', errors=[], options=none)
    yield one('overflow by option', BUMP, 1, 'refuted', args=['-overflow', f], errors=over, options={'overflow': True, 'int32': False})
    yield one('overflow with two dashes', BUMP, 1, 'refuted', args=['--overflow', f], errors=over)
    yield one('overflow asked for in the file', '// ##(--overflow)\n' + BUMP, 1, 'refuted', errors=[{'kind': 'integer_overflow_error', 'line': 6}], options={'overflow': True, 'int32': False})
    yield one('in-file option at the end of a line', BUMP.replace('package p', 'package p // see ##(--overflow)'), 1, 'refuted', errors=over)
    small = BUMP.replace('ensures', 'requires x <= 2147483647\nensures')
    yield one('64-bit int holds it', small, 0, 'proved', args=['-overflow', f], errors=[])
    yield one('32-bit int does not', small, 1, 'refuted', args=['-overflow', '-int32', f], errors=[{'kind': 'integer_overflow_error', 'line': 6}], options={'overflow': True, 'int32': True})
    yield one('options of file and command line are joined', '// ##(--overflow)\n' + small, 1, 'refuted', args=['-int32', f], errors=[{'kind': 'integer_overflow_error', 'line': 7}], options={'overflow': True, 'int32': True})
    yield one('int32 alone', GOOD, 2, 'undecided', args=['-int32', f], names=['int32'])
    for opt in ('-I ./', '--backend SILICON', '--hyperMode on', '--disableNL', '--nooverflow', '--overflow=true', '--int32 --chop 3', '-i b.gobra'):
        bad = next(x for x in opt.split() if x not in ('--overflow', '--int32'))
        yield one(f'in-file {opt}', f'// ##({opt})\n' + GOOD, 2, 'undecided', names=[bad])
    for opt in (['--backend', 'SILICON'], ['-I', '.'], ['--include', '.'], ['--z3Exe', 'z3'], ['--hyperMode', 'on'], ['--packageTimeout', '9s'], ['--parseOnly'], ['--noVerify'], ['--config', 'gobra.json'], ['--chop', '2'], ['--eraseGhost'], ['--disableNL'],
                ['-dir', '.'], ['-spec', 'goproof.spec.json'], ['-tags', 'x'], ['-goos', 'linux'], ['-goarch', 'arm64'], ['-cache', 'x'], ['-mode', 'report'], ['-precision', 'full'], ['-frobnicate']):
        yield one('option ' + ' '.join(opt), GOOD, 2, args=opt + [f], names=[opt[0].lstrip('-')], report=False)
    yield one('option -i', GOOD, 2, args=['-i', f], names=['-i'], report=False)
    yield one('option after the file', BUMP, 2, args=[f, '-overflow'], names=['-overflow'], report=False)
    for d in ('0s', '-1s', '61s', 'soon'): yield one(f'solve-timeout {d}', GOOD, 2, args=['-solve-timeout', d, f], names=['solve-timeout'], report=False)
    # inputs
    yield case('no file', [], 2, report=False)
    yield case('two files', [f, '{tmp}/b.gobra'], 2, files={'a.gobra': GOOD, 'b.gobra': GOOD}, names=['b.gobra'], report=False)
    yield case('missing file', [f], 2, 'undecided', names=['a.gobra'])
    yield case('a directory', ['{tmp}'], 2, names=['.gobra'], files={'a.gobra': GOOD}, report=False)
    yield case('a directory named like a file', ['{tmp}/d.gobra'], 2, 'undecided', names=['d.gobra'], files={'d.gobra/a.gobra': GOOD})
    yield case('a Go file', ['{tmp}/a.go'], 2, names=['.gobra'], files={'a.go': GOOD}, report=False)
    yield case('a locked manifest', ['{tmp}/goproof.spec.json'], 2, names=['.gobra'], files={'goproof.spec.json': '{"package": "p", "obligations": []}'}, report=False)
    yield case('a Gobra job file', ['{tmp}/gobra.json'], 2, names=['.gobra'], files={'gobra.json': '{}'}, report=False)
    yield case('standard input', ['-'], 2, names=['.gobra'], report=False)
    yield one('a member by line', GOOD, 2, args=[f + '@5'], names=['.gobra'], report=False)
    # malformed or outside the subset
    for name, text in (('empty file', ''), ('no package clause', GOOD.split('\n', 2)[2]), ('no functions', 'package p\n'), ('missing brace', GOOD[:-2]), ('cut-off clause', GOOD.replace('n + 1\nfunc', '\nfunc')),
                       ('clause without a function', GOOD + '\nrequires true\n'), ('open comment', GOOD + '/* '), ('not text', 'package p\x00\x01\x02\n'), ('two statements run together', GOOD.replace('return n + 1', 'return n + 1 n')),
                       ('an import', 'package p\n\nimport "sync"\n\nfunc f(m *sync.Mutex) { }\n'), ('a channel', 'package p\n\nfunc f(c chan int) {\n\tc <- 1\n}\n'), ('a map', 'package p\n\nfunc f() {\n\tm := map[int]int{1: 2}\n\tassert m[1] == 2\n}\n'),
                       ('a goroutine', GOOD + '\nfunc g(n int) {\n\tgo next(n)\n}\n'), ('a predicate', GOOD + '\npred q(x *int) { acc(x) }\n'), ('assume', GOOD.replace('\treturn', '\tassume false\n\treturn')),
                       ('one supported and one unsupported function', GOOD + '\nfunc g(s string) {\n}\n'), ('a function without a body', GOOD + '\nensures r == 0\nfunc g(n int) (r int)\n')):
        yield one(name, text, 2, 'undecided', errors=[])
    # A contract without a body is trusted by Gobra. Native must not prove anything with it.
    yield one('a promise without a body', 'package p\n\nensures r == x + 1\npure func h(x int) (r int)\n\nensures r == x + 1\nfunc g(x int) (r int) {\n\treturn h(x)\n}\n', 2, 'undecided', args=['-overflow', f], errors=[])
    big = {'a.gobra': {'repeat': '// filler\n', 'times': 200000, 'then': GOOD}}
    yield case('a file above the size limit', [f], 2, 'undecided', files=big)
    # report
    yield case('report over the input', ['-report', f, f], 2, files={'a.gobra': GOOD}, names=['report'], report=False)
    yield case('report over the input by another path', ['-report', '{tmp}/./a.gobra', f], 2, files={'a.gobra': GOOD}, names=['report'], report=False)
    yield case('report that cannot be written', ['-report', '{tmp}/none/r.json', f], 2, files={'a.gobra': GOOD}, names=['report'], report=False)

def commands():
    """The annotated-Go commands take no file."""
    for cmd in ([], ['check'], ['gate'], ['lock']):
        yield {'name': 'not raw: ' + ' '.join(cmd + ['a.gobra']), 'command': cmd, 'args': ['{tmp}/a.gobra'], 'exit': 2, 'files': {'a.gobra': GOOD}, 'no_report': True}

def text_of(v):
    return v if isinstance(v, str) else v['repeat'] * v['times'] + v['then']

def run(binary, docs, c):
    """Problems of one case, as text."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp).resolve()
        for name, body in c.get('files', {}).items():
            p = tmp / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_bytes(text_of(body).encode())
        fill = lambda a: a.replace('{tmp}', str(tmp)).replace('{docs}', str(docs))
        args, report = [fill(a) for a in c['args']], tmp / 'report.json'
        if not c.get('no_report'): args = ['-report', str(report)] + args
        before = {p: p.read_bytes() for p in tmp.rglob('*') if p.is_file()}
        r = subprocess.run([str(binary)] + c.get('command', ['raw']) + args, capture_output=True, text=True, timeout=90, cwd=tmp, stdin=subprocess.DEVNULL)
        said, bad = r.stdout + r.stderr, []
        if r.returncode != c['exit']: bad.append(f"exit {r.returncode}, want {c['exit']}")
        if any(not p.exists() or p.read_bytes() != b for p, b in before.items()): bad.append('an input was changed')
        if 'panic' in said or 'goroutine ' in said: bad.append('crashed')
        if c['exit'] and not r.stderr.strip() and c['exit'] == 2: bad.append('exit 2 without a word on stderr')
        for n in c.get('names', []):
            if n not in said: bad.append(f'does not name {n!r}')
        if c['exit'] != 0 and 'result: proved' in said: bad.append('claims a proof')
        if c.get('no_report'): return bad + ([said[-300:]] if bad else [])
        if not report.exists(): return bad + ['no report', said[-300:]]
        d = json.loads(report.read_text())
        want = {0: 'proved', 1: 'refuted', 2: 'undecided'}[c['exit']]
        if (d['schema'], d['verdict'], d['exit_code']) != ('goproof-native-raw-v1', c.get('verdict', want), c['exit']): bad.append(f"report says {d['schema']} {d['verdict']} {d['exit_code']}")
        source = pathlib.Path(args[-1])
        if source.is_file() and c['name'] != 'a file above the size limit' and d['sha256'] != hashlib.sha256(source.read_bytes()).hexdigest(): bad.append('wrong sha256')
        got = sorted((e['line'], e['kind']) for e in d['errors'])
        if 'errors' in c:
            need = sorted((e['line'], e['kind']) for e in c['errors'])
            same = len(got) == len(need) and all(a == b and k and (k == w or k.startswith(w + ':')) for (a, k), (b, w) in zip(got, need))
            if not same: bad.append(f'errors {got}, want {need}')
        status = {f['function']: f['status'] for f in d['functions']}
        if 'functions' in c and status != c['functions']: bad.append(f'functions {status}')
        if 'options' in c and {k: d['options'][k] for k in ('overflow', 'int32')} != c['options']: bad.append(f"options {d['options']}")
        if c['exit'] == 0 and (not status or set(status.values()) != {'proved'} or got): bad.append(f'proved with {status} {got}')
        if c['exit'] == 2 and not d['error'] and 'undecided' not in status.values(): bad.append('undecided without a reason')
        return bad + ([said[-300:]] if bad else [])

if __name__ == '__main__':
    if sys.argv[1] == 'generate':
        cases = list(upstream(pathlib.Path(sys.argv[2]))) + list(written()) + list(commands())
        assert len({c['name'] for c in cases}) == len(cases)
        json.dump({'cases': cases}, sys.stdout, indent=1); print()
    else:
        binary, docs = pathlib.Path(sys.argv[2]).resolve(), pathlib.Path(sys.argv[3]).resolve()
        cases = json.load(open(sys.argv[4] if len(sys.argv) > 4 else docs / 'raw-cli/contract.json'))['cases']
        failed = 0
        for c in cases:
            bad = run(binary, docs, c)
            if bad: failed += 1; print('FAIL', c['name'], '|', '; '.join(bad))
        print(f'{len(cases) - failed} of {len(cases)} cases hold')
        raise SystemExit(bool(failed))
