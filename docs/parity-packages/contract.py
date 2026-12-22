"""Black-box contract of `goproof-native package`. Knows nothing of its source.

    contract.py generate DOCS > contract.json
    contract.py check BINARY DOCS [CONTRACT]

Expected outcomes of upstream files come from ../manifest.json, that is from
their ExpectedOutput annotations. The other cases are written out here.
In arguments {tmp} is a fresh directory that holds the case's files, {docs} is DOCS.
"""
import hashlib, json, pathlib, subprocess, sys, tempfile

LIB = {'lib/a/a.gobra': 'package a\n\nconst Answer = 42\n\nensures r == n + 1\nfunc next(n int) (r int) {\n\tr = n + 1\n}\n',
       'lib/b/b.gobra': 'package b\n\nconst Answer = 42\n\nensures r == n + 2\nfunc next(n int) (r int) {\n\tr = n + 1\n}\n'}
NEXT = 'package main\n\nimport "lib/a"\n\nfunc f() {\n\tvar x int\n\tx = a.next(1)\n\tassert x == 2\n\tassert a.Answer == 42\n}\n'
BAD = NEXT.replace('x == 2', 'x == 3')

def case(name, args, exit, verdict=None, errors=None, names=None, files=None, functions=None, options=None, sources=None, imports=None, includes=None, report=True):
    c = {'name': name, 'args': args, 'exit': exit}
    for k, v in (('verdict', verdict), ('errors', errors), ('names', names), ('files', files), ('functions', functions), ('options', options), ('sources', sources), ('imports', imports), ('includes', includes)):
        if v is not None: c[k] = v
    if not report: c['no_report'] = True
    return c

def upstream(docs):
    """Every pinned case, run exactly as upstream does. -I is the case directory. A same-package directory is verified as
    the directory; a regressions case is one root file, as GobraPackageTests and GobraTests run them."""
    for row in json.load(open(docs / 'parity-packages/manifest.json'))['cases']:
        base = '{docs}/parity-packages/' + row['dir']
        diags = row['reference'].get('diagnostics', [])
        errors = [{'file': f, 'kind': k, 'line': l} for f, l, k in sorted([d['file'], d['line'], d['kind']] for d in diags)]
        target = base if len(row['roots']) > 1 else base + '/' + row['roots'][0]
        roots = {n.split('/')[-1]: h for n, h in row['files'].items() if '/' not in n}
        yield case('upstream ' + row['id'], ['-I', base, target], 1 if diags else 0, 'refuted' if diags else 'proved', errors=errors, sources=roots)

T = '{tmp}/m.gobra'

def one(name, exit, verdict, files, args=(), target=T, **k):
    """Options come first, the target last: target, T unless another is named."""
    return case(name, list(args) + [target], exit, verdict, files=files, **k)

NONE = {'overflow': False, 'int32': False}

def written():
    only = {'m.gobra': NEXT}
    inc = ('-I', '{tmp}')
    A = 'a.gobra'
    NOINT = {'includes': []}
    yield one('proof with an import', 0, 'proved', {**LIB, **only}, inc, functions={'f': 'proved', 'next': 'proved'}, includes=['{tmp}'])
    yield one('refuted caller', 1, 'refuted', {**LIB, 'm.gobra': BAD}, inc, errors=[{'file': 'm.gobra', 'kind': 'assert_error', 'line': 8}],
             functions={'f': 'refuted', 'next': 'proved'})
    # the callee is wrong: Gobra trusts its ensures, so the assertion of f fails against it. The error of the
    # imported callee is reported on its function, not as an error of the verified package.
    wrong = {**LIB, 'lib/a/a.gobra': LIB['lib/a/a.gobra'].replace('r == n + 1', 'r == n + 2'), **only}
    yield one('refuted callee: the caller fails against its contract', 1, 'refuted', wrong, inc, errors=[{'file': 'm.gobra', 'kind': 'assert_error', 'line': 8}],
              functions={'f': 'refuted', 'next': 'refuted'}, names=['next'])
    yield one('no include directory: the import cannot be resolved', 2, 'undecided', {**LIB, **only}, (), names=['lib/a'])
    yield one('missing package', 2, 'undecided', dict(only), inc, names=['lib/a'])
    yield one('package of the import path exists but is empty', 2, 'undecided', {**only, 'lib/a/README.md': 'x'}, inc, names=['lib/a'])
    yield one('first include directory that has the package wins', 0, 'proved', {**only, 'x/lib/a/a.gobra': LIB['lib/a/a.gobra'], 'y/lib/a/a.gobra': LIB['lib/b/b.gobra']},
              ('-I', '{tmp}/x', '-I', '{tmp}/y'), functions={'f': 'proved', 'next': 'proved'}, includes=['{tmp}/x', '{tmp}/y'])
    yield one('second include directory is used when the first lacks the package', 0, 'proved', {**LIB, **only}, ('-I', '{tmp}/x', '-I', '{tmp}'))
    yield one('an include directory without the package is not an error', 0, 'proved', {**LIB, **only}, ('-I', '{tmp}/none', '-I', '{tmp}'))
    # -I in the file
    yield one('-I in the file is honoured', 0, 'proved', {**LIB, 'm.gobra': '// ##(-I ./)\n' + NEXT}, (), includes=['{tmp}'])
    yield one('-I in the file relative to the file, not the working directory', 0, 'proved', {**LIB, 'sub/m.gobra': '// ##(-I ./)\n' + NEXT, 'sub/lib/a/a.gobra': LIB['lib/a/a.gobra']},
              (), target='{tmp}/sub/m.gobra', functions={'f': 'proved', 'next': 'proved'})
    yield one('-I in the file does not reach the command line include directories', 2, 'undecided', {**LIB, 'sub/m.gobra': '// ##(-I ./)\n' + NEXT}, (), target='{tmp}/sub/m.gobra', names=['lib/a'])
    # target
    yield one('a directory as target', 0, 'proved', {**LIB, 'pkg/m.gobra': NEXT}, inc, target='{tmp}/pkg', functions={'f': 'proved', 'next': 'proved'})
    yield one('a directory without a gobra file', 2, 'undecided', {'pkg/README.md': 'x'}, (), target='{tmp}/pkg')
    yield one('another package in the directory is left alone', 0, 'proved', {**LIB, 'm.gobra': NEXT, 'other.gobra': 'package other\n\nfunc q() {\n\tassert 1 == 2\n}\n'}, inc,
              functions={'f': 'proved', 'next': 'proved'})
    yield one('a directory of two packages is undecided', 2, 'undecided', {**LIB, 'm.gobra': NEXT, 'other.gobra': 'package other\n\nfunc q() {\n\tassert 1 == 2\n}\n'}, inc, target='{tmp}',
              names=['other.gobra'])
    yield one('a file whose package clause cannot be read', 2, 'undecided', {**LIB, 'm.gobra': NEXT, 'broken.gobra': 'not a package\n'}, inc, target='{tmp}', names=['broken.gobra'])
    yield one('files are added in name order', 0, 'proved', {**LIB, 'm.gobra': NEXT, 'a0.gobra': 'package main\n\nfunc g() {\n\tassert 2 == 2\n}\n'}, inc, target='{tmp}', functions={'g': 'proved', 'f': 'proved', 'next': 'proved'})
    yield one('a dot file is not a package file', 0, 'proved', {**LIB, 'm.gobra': NEXT, '.hidden.gobra': 'package main\n\nfunc h() {\n\tassert 1 == 2\n}\n'}, inc, target='{tmp}', functions={'f': 'proved', 'next': 'proved'})
    yield one('a file above the size limit', 2, 'undecided', {'m.gobra': {'repeat': '// filler\n', 'times': 200000, 'then': NEXT}}, ())
    # two files of one package, the upstream same_package/basic shape
    two = {'a/1a.gobra': 'package pkg\n\nfunc foo() {\n\tvar x int\n\tx = bar()\n\tassert x == 1\n}\n', 'a/1b.gobra': 'package pkg\n\nensures res == 1\nfunc bar() (res int) {\n\tres = 1\n}\n'}
    yield one('two files as one package: the directory', 0, 'proved', two, (), target='{tmp}/a', functions={'foo': 'proved', 'bar': 'proved'})
    # a file target is that file alone, as Gobra's regressions harness verifies one file
    yield one('a file target is one file: bar alone', 0, 'proved', two, (), target='{tmp}/a/1b.gobra', functions={'bar': 'proved'})
    # a file alone that calls a function of another file of its package: undefined, as Gobra's regressions harness sees it
    yield one('a file target is one file: a call into another file is undefined', 1, 'refuted', two, (), target='{tmp}/a/1a.gobra',
              errors=[{'file': '1a.gobra', 'kind': 'type_error', 'line': 5}])
    # Gobra trusts the ensures of bar, so the assertion of foo fails against it; the oracle agrees.
    yield one('a callee in the other file is refuted', 1, 'refuted', {'a/1a.gobra': two['a/1a.gobra'], 'a/1b.gobra': 'package pkg\n\nensures res == 2\nfunc bar() (res int) {\n\tres = 1\n}\n'}, (), target='{tmp}/a',
              errors=[{'file': '1b.gobra', 'kind': 'postcondition_error', 'line': 3}, {'file': '1a.gobra', 'kind': 'assert_error', 'line': 6}], functions={'foo': 'refuted', 'bar': 'refuted'})
    # type errors, exact sites
    yield one('a name defined twice', 1, 'refuted', {'m.gobra': 'package main\n\nconst A = 1\n\nconst A = 2\n\nfunc f() {\n\tassert A == 1\n}\n'}, (),
              errors=[{'file': 'm.gobra', 'kind': 'type_error', 'line': 3}, {'file': 'm.gobra', 'kind': 'type_error', 'line': 5}, {'file': 'm.gobra', 'kind': 'type_error', 'line': 8}])
    yield one('a name defined twice in two files', 1, 'refuted', {'a/1a.gobra': 'package pkg\n\nconst A = 1\n', 'a/1b.gobra': 'package pkg\n\nconst A = 2\n\nfunc f() {\n\tassert A == 1\n}\n'}, (), target='{tmp}/a',
              errors=[{'file': '1a.gobra', 'kind': 'type_error', 'line': 3}, {'file': '1b.gobra', 'kind': 'type_error', 'line': 3}, {'file': '1b.gobra', 'kind': 'type_error', 'line': 6}])
    yield one('a qualifier used twice', 1, 'refuted', {**LIB, 'm.gobra': 'package main\n\nimport b "lib/a"\nimport b "lib/a"\n\nfunc f() {\n}\n'}, inc,
              errors=[{'file': 'm.gobra', 'kind': 'type_error', 'line': 3}, {'file': 'm.gobra', 'kind': 'type_error', 'line': 4}])
    yield one('an unknown qualifier', 1, 'refuted', {'m.gobra': 'package main\n\nfunc f() {\n\tassert a.Answer == 42\n}\n'}, (), errors=[{'file': 'm.gobra', 'kind': 'type_error', 'line': 4}])
    yield one('a dot import twice of one package', 1, 'refuted', {**LIB, 'm.gobra': 'package main\n\nimport . "lib/a"\nimport . "lib/a"\n\nfunc f() {\n\tassert Answer == 42\n}\n'}, inc,
              errors=[{'file': 'm.gobra', 'kind': 'type_error', 'line': 7}])
    yield one('ambiguous unqualified name', 1, 'refuted', {**LIB, 'm.gobra': 'package main\n\nimport . "lib/a"\nimport . "lib/b"\n\nfunc f() {\n\tassert Answer == 42\n\tassert next(1) == 2\n}\n'}, inc,
              errors=[{'file': 'm.gobra', 'kind': 'type_error', 'line': 7}, {'file': 'm.gobra', 'kind': 'type_error', 'line': 8}])
    yield one('own name wins over an unqualified import', 0, 'proved', {**LIB, 'm.gobra': 'package main\n\nimport . "lib/a"\n\nensures r == 1\nfunc next(n int) (r int) {\n\tr = 1\n}\n\nfunc f() {\n\tvar x int\n\tx = next(1)\n\tassert x == 1\n}\n'}, inc,
              functions={'f': 'proved', 'next': 'proved'})
    # imports that cannot be used
    yield one('import cycle', 2, 'undecided', {'m.gobra': 'package main\n\nimport "lib/c"\n\nfunc f() {\n}\n', 'lib/c/c.gobra': 'package c\n\nimport "main"\n\nfunc g() {\n}\n'}, inc)
    yield one('imported package has an error', 2, 'undecided', {'m.gobra': NEXT, 'lib/a/a.gobra': 'package a\n\nconst A = 1\nconst A = 2\n'}, inc)
    yield one('imported directory holds two packages', 2, 'undecided', {'m.gobra': NEXT, 'lib/a/a.gobra': LIB['lib/a/a.gobra'], 'lib/a/x.gobra': 'package x\n'}, inc)
    # options
    over = {'m.gobra': 'package main\n\nfunc f() {\n\tvar x int\n\tx = 9223372036854775807\n\tx = x + 1\n}\n'}
    yield one('integers are unbounded', 0, 'proved', over, (), includes=[])
    yield one('overflow is not checked in this slice', 2, 'undecided', over, ('-overflow',), names=['-overflow'], report=False)
    yield one('int32 is not checked in this slice', 2, 'undecided', over, ('-int32',), names=['-int32'], report=False)
    yield one('no time to decide', 2, 'undecided', {**LIB, **only}, inc + ('-solve-timeout', '1ns'))
    for opt in ('--backend SILICON', '--chop 3', '--overflow', '--int32', '--overflow=true', '--include .'):
        yield one(f'in-file {opt}', 2, 'undecided', {**LIB, 'm.gobra': '// ##(' + opt + ')\n' + NEXT}, inc, names=[opt.split()[0]])
    yield one('in-file -I alone', 2, 'undecided', {**LIB, 'm.gobra': '// ##(-I)\n' + NEXT}, inc, names=['-I without a directory'])
    for opt in (['--backend', 'SILICON'], ['--include', '.'], ['-i', '.'], ['--directory', '.'], ['--recursive'], ['--parseOnly'], ['--noVerify'], ['--chop', '2']):
        yield one('option ' + ' '.join(opt), 2, 'undecided', {**LIB, **only}, inc + tuple(opt), names=[opt[0].lstrip('-')], report=False)
    yield one('option --overflow=true', 2, 'undecided', {**LIB, **only}, inc + ('--overflow=true',), names=['overflow'], report=False)
    yield one('two targets', 2, 'undecided', {**LIB, **only}, inc + (T,), names=['unexpected'], report=False)
    yield one('a go file as target', 2, 'undecided', {'m.go': 'package main\n'}, (), target=T, names=['.gobra'])
    yield one('a missing target', 2, 'undecided', {}, (), target='{tmp}/none')
    # report
    yield one('report over an input', 2, 'undecided', {**LIB, **only}, ('-report', T), names=['report'], report=False)
    yield one('report over an imported input', 2, 'undecided', {**LIB, **only}, ('-report', '{tmp}/lib/a/a.gobra'), names=['report'], report=False)
    yield one('report that cannot be written', 2, 'undecided', {**LIB, **only}, ('-report', '{tmp}/none/r.json'), names=['report'], report=False)
    yield one('report with sources and imports', 0, 'proved', {**LIB, **only}, inc, functions={'f': 'proved', 'next': 'proved'},
              sources={'m.gobra': hashlib.sha256(NEXT.encode()).hexdigest()}, imports=[{'path': 'lib/a', 'files': {'a.gobra': hashlib.sha256(LIB['lib/a/a.gobra'].encode()).hexdigest()}}])
    # unsupported language, inside a package that has imports
    yield one('a loop is not in this slice', 2, 'undecided', {**LIB, 'm.gobra': 'package main\n\nimport "lib/a"\n\nfunc f() {\n\tfor i := 0; i < 3; i++ {\n\t}\n}\n'}, inc, errors=[])
    yield one('a call inside an expression', 2, 'undecided', {**LIB, 'm.gobra': 'package main\n\nimport "lib/a"\n\nfunc f() {\n\tvar x int\n\tx = a.next(1) + 1\n}\n'}, inc, errors=[])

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
        r = subprocess.run([str(binary), 'package'] + args, capture_output=True, text=True, timeout=90, cwd=tmp, stdin=subprocess.DEVNULL)
        said, bad = r.stdout + r.stderr, []
        if r.returncode != c['exit']: bad.append(f"exit {r.returncode}, want {c['exit']}")
        if any(not p.exists() or p.read_bytes() != b for p, b in before.items()): bad.append('an input was changed')
        if 'panic' in said or 'goroutine ' in said: bad.append('crashed')
        for n in c.get('names', []):
            if n not in said: bad.append(f'does not name {n!r}')
        if c['exit'] != 0 and 'result: proved' in said: bad.append('claims a proof')
        if not c.get('no_report') and c['name'] != 'report that cannot be written' and 'report' not in c.get('names', []):
            if not report.exists(): return bad + ['no report', said[-300:]]
            d = json.loads(report.read_text())
            want = {0: 'proved', 1: 'refuted', 2: 'undecided'}[c['exit']]
            if (d['schema'], d['verdict'], d['exit_code']) != ('goproof-native-package-v1', c.get('verdict', want), c['exit']): bad.append(f"report says {d['schema']} {d['verdict']} {d['exit_code']}")
            if c['exit'] != 2 and d['error']: bad.append(f"proved or refuted with error {d['error']!r}")
            got = sorted((e['file'], e['line'], e['kind']) for e in d['errors'])
            if 'errors' in c:
                need = sorted((e['file'], e['line'], e['kind']) for e in c['errors'])
                if not (len(got) == len(need) and all(g[:2] == n[:2] and g[2] and (g[2] == n[2] or g[2].startswith(n[2] + ':')) for g, n in zip(got, need))): bad.append(f'errors {got}, want {need}')
            status = {f['function']: f['status'] for f in d['functions']}
            if 'functions' in c and status != c['functions']: bad.append(f'functions {status}')
            if 'includes' in c and d['options'].get('includes') != [fill(x) for x in c['includes']]: bad.append(f"includes {d['options'].get('includes')}")
            have = {x['name']: x['sha256'] for x in d['sources']}
            if 'sources' in c:
                want_s = {k.split('/')[-1]: v for k, v in c['sources'].items()}
                if any(have.get(k) != v for k, v in want_s.items()): bad.append(f'sources {sorted(have)}')
            if 'imports' in c and [{k: x[k] for k in ('path', 'files')} for x in d['imports']] != c['imports']: bad.append(f"imports {d['imports']}")
            if c['exit'] == 0 and (not status or set(status.values()) != {'proved'} or got): bad.append(f'proved with {status} {got}')
            if c['exit'] == 2 and not d['error'] and 'undecided' not in status.values(): bad.append('undecided without a reason')
        return bad + ([said[-400:]] if bad else [])

if __name__ == '__main__':
    if sys.argv[1] == 'generate':
        cases = list(upstream(pathlib.Path(sys.argv[2]))) + list(written())
        assert len({c['name'] for c in cases}) == len(cases)
        json.dump({'cases': cases}, sys.stdout, indent=1); print()
    else:
        binary, docs = pathlib.Path(sys.argv[2]).resolve(), pathlib.Path(sys.argv[3]).resolve()
        cases = json.load(open(sys.argv[4] if len(sys.argv) > 4 else docs / 'parity-packages/contract.json'))['cases']
        failed = 0
        for c in cases:
            bad = run(binary, docs, c)
            if bad: failed += 1; print('FAIL', c['name'], '|', '; '.join(bad))
        print(f'{len(cases) - failed} of {len(cases)} cases hold')
        raise SystemExit(bool(failed))
