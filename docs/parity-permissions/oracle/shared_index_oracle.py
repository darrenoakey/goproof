"""Independent bounded oracle for the shared-index loop fixtures.

Shares no code with the verifier. It takes the loop of shared-index-simple,
varies its guard, start, invariants and store, and decides each variant by
enumerating every state with at most LIMIT elements and small cell values.
"proved" here means only that no such state fails. A counterexample is real.

Checks run in Viper's order: each invariant is well formed in an arbitrary state
allowed by the ones before it, then established, then one iteration, then the
postcondition. The first kind of failure is recorded, at its first line.

Usage: python3 -I shared_index_oracle.py REFERENCE_DIR > shared_index_oracle.json
"""
import json, pathlib, re, sys
from itertools import product

LIMIT, VALUES = 3, (0, 1, 2)
OPS = {'<': lambda a, b: a < b, '<=': lambda a, b: a <= b, '!=': lambda a, b: a != b}
STORES = {'s[i] + n': lambda v, n: v + n, 's[i] + 1': lambda v, n: v + 1, 'n': lambda v, n: n}
SHAPES = list(product(['<', '<=', '!='], [0, 1], ['<=', '<'], ['<=', '<'], ['<', '<='], STORES))

def source(shape):
    guard, start, top, keep, done, store = shape
    return f'''package pkg

requires forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])
ensures  forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])
ensures  forall k int :: 0 <= k && k < len(s) ==> s[k] == old(s[k]) + n
func incr (s []int, n int) {{

  invariant 0 <= i && i {top} len(s)
  invariant forall k int :: 0 <= k && k < len(s) ==> acc(&s[k])
  invariant forall k int :: i {keep} k && k < len(s) ==> s[k] == old(s[k])
  invariant forall k int :: 0 <= k && k {done} i ==> s[k] == old(s[k]) + n
  for i := {start}; i {guard} len(s); i += 1 {{
    s[i] = {store}
  }}
}}
'''

def decide(shape):
    guard, start, top, keep, done, store = shape
    found = {}
    def fail(phase, line, kind):
        found.setdefault(phase, set()).add((line, kind))
    for size in range(LIMIT + 1):
        ks = range(-2, size + 3)
        def bound(i):
            return 0 <= i and OPS[top](i, size)
        def kept(i):
            return [k for k in ks if OPS[keep](i, k) and k < size]
        def finished(i):
            return [k for k in ks if 0 <= k and OPS[done](k, i)]
        def holds(i, now, old, n):
            """First invariant that is false, by line. All are well formed by now."""
            if not bound(i):
                return 8
            if any(now[k] != old[k] for k in kept(i)):
                return 10
            if any(now[k] != old[k] + n for k in finished(i)):
                return 11
            return None
        for i in range(-1, size + 3):
            if not bound(i):
                continue
            for line, reads in ((10, kept(i)), (11, finished(i))):
                if any(not 0 <= k < size for k in reads):
                    fail(0, line, 'invariant_not_well_formed:permission_error')
                    break
        if 0 in found:
            continue
        for old in product(VALUES, repeat=size):
            for n in VALUES:
                if line := holds(start, old, old, n):
                    fail(1, line, 'invariant_establishment_error:assertion_error')
                for i in range(size + 2):
                    for now in product(range(5), repeat=size):
                        if holds(i, now, old, n):
                            continue
                        if not OPS[guard](i, size):
                            if any(now[k] != old[k] + n for k in range(size)):
                                fail(3, 5, 'postcondition_error:assertion_error')
                            continue
                        if not i < size:
                            fail(2, 13, 'assignment_error:permission_error')
                            continue
                        after = list(now)
                        after[i] = STORES[store](now[i], n)
                        if line := holds(i + 1, after, old, n):
                            fail(2.5, line, 'invariant_preservation_error:assertion_error')
    if not found:
        return {'verdict': 'proved'}
    line, kind = min(found[min(found)])
    return {'verdict': 'counterexample', 'line': line, 'kind': kind}

def annotated(path):
    out, pending, current = {}, None, None
    for i, text in enumerate(path.read_text().splitlines(), 1):
        if m := re.fullmatch(r'\s*//:: ExpectedOutput\((.*)\)\s*', text):
            pending = {'verdict': 'counterexample', 'line': i + 1, 'kind': m[1]}
        elif m := re.match(r'func (\w+) ?\(', text):
            current = m[1]
            out[current] = {'verdict': 'proved'}
        elif pending:
            out[current], pending = pending, None
    return out

def main():
    ref = pathlib.Path(sys.argv[1])
    names = ['shared-index-simple', 'shared-index-impl-error', 'shared-index-spec-error']
    fixtures = {n: annotated(ref / f'{n}.gobra') for n in names}
    # The model must reproduce upstream's own verdicts for the three pinned loops.
    for name, shape in zip(names, [('<', 0, '<=', '<=', '<', 's[i] + n'), ('<=', 0, '<=', '<=', '<', 's[i] + n'), ('<', 0, '<=', '<', '<=', 's[i] + n')]):
        got, want = decide(shape), fixtures[name]['incr']
        assert (got['verdict'], got.get('kind')) == (want['verdict'], want.get('kind')), (name, got, want)
    programs = [{'source': source(s), 'functions': {'incr': decide(s)}} for s in SHAPES]
    json.dump({'bounded_to_length': LIMIT, 'fixtures': fixtures, 'programs': programs}, sys.stdout, indent=1)
    print()

if __name__ == '__main__':
    main()
