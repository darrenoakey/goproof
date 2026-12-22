"""Independent oracle for `decreases` on loops, built on loop_oracle.py.

Shares no code with the verifier. The rule is the one Viper's termination plugin
generates (silver f02e7010, MethodCheck.scala, DecreasesCheck.scala, int.vpr):

- the measure is evaluated when an iteration starts;
- when the iteration ends, which `continue` also does, and the loop condition
  still holds, the measure must be smaller and its old value at least 0;
- this comes before the invariants are checked again;
- an iteration left by `break`, or by `continue` to an outer loop, is not
  checked by the loop that it leaves.

Integers and exactness are as in loop_oracle.py.

Usage: termination_oracle.py check REFERENCE_DIR | generate [SEED]
"""
import importlib.util, json, pathlib, random, re, sys

spec = importlib.util.spec_from_file_location('loop_oracle', pathlib.Path(__file__).with_name('loop_oracle.py'))
base = importlib.util.module_from_spec(spec); spec.loader.exec_module(base)
KIND = 'loop_termination_error'

class Parser(base.Parser):
    def __init__(self, text):
        super().__init__(text); self.measures = {}
    def loop(self, label):
        start = self.i
        for kind, line, e in self.clauses(('invariant', 'decreases')):
            if kind == 'decreases':
                if e is None: raise base.Unsupported('empty loop measure')
                self.measures[self.count + 1] = (line, e)
        self.i = start
        return super().loop(label)

class Run(base.Run):
    def __init__(self, measures):
        super().__init__(True); self.measures = measures
    def loop(self, st, names, states):
        """As in loop_oracle, with the start value of the measure kept beside each state."""
        _, _, number, invariants, init, cond, post, body = st
        depth, names = len(names), list(names)
        if init:
            f = self.fn(init[3], names)
            if init[0] == 'new': states = {s + (f(s),) for s in states}; names.append(init[2])
            else: states = self.block([init], names, states)['next']
        for line, e in invariants: states = self.check(e, names, states, line, 'invariant_establishment_error')
        bounds = {}
        for _, e in invariants: base.box(e, bounds)
        for name in sorted(base.forgotten(st, True) & set(names)):
            i = len(names) - 1 - names[::-1].index(name)
            sample = next(iter(states), None)
            if sample is None: break
            domain = (False, True) if isinstance(sample[i], bool) else base.BOX
            if domain is base.BOX and not (bounds.get((name, '>'), -99) >= base.BOX[0] and bounds.get((name, '<'), 99) <= base.BOX[-1]): self.exact = False
            states = {s[:i] + (v,) + s[i + 1:] for s in states for v in domain}
        for _, e in invariants:
            f = self.fn(e, names); states = {s for s in states if f(s)}
        going, out = self.fn(cond, names), {}
        def leave(o, ss):
            if ss: out.setdefault(o, set()).update(s[:depth] for s in ss)
        leave('next', {s for s in states if not going(s)})
        states = {s for s in states if going(s)}
        line, measure = self.measures.get(number, (0, ('lit', 0)))
        size, inner = self.fn(measure, names), names + ['(old)']
        again = set()
        for o, ss in self.block(body, inner, {s + (size(s),) for s in states}).items():
            if o in ('next', ('continue', number)): again |= ss
            else: leave('next' if o == ('break', number) else o, ss)
        if post and again: again = self.block([post], inner, again)['next']
        if number in self.measures:
            good = {s for s in again if not going(s) or size(s) < s[-1] and s[-1] >= 0}
            if len(good) != len(again): self.points.add((line, KIND))
            again = good
        for at, e in invariants: again = self.check(e, inner, again, at, 'invariant_preservation_error')
        return out

def decide(text):
    """(verdict, points, exact, number of loops, number of measures) of a one-function program"""
    p = Parser(text); fn, = p.program()
    return judge(p, fn)

def judge(p, fn):
    r = Run(p.measures); names = fn['params'] + fn['results']
    states, bounds = {()}, {}
    for _ in fn['params']: states = {s + (v,) for s in states for v in base.BOX}
    states = {s + (0,) * len(fn['results']) for s in states}
    for k, _, e in fn['spec']:
        if k == 'requires':
            f = r.fn(e, names); states = {s for s in states if f(s)}; base.box(e, bounds)
    for v in fn['params']:
        if not (bounds.get((v, '>'), -99) >= base.BOX[0] and bounds.get((v, '<'), 99) <= base.BOX[-1]): r.exact = False
    if not states: raise base.Unsupported('empty requires')
    end = r.block(fn['body'], names, states).get('next', set())
    for k, line, e in fn['spec']:
        if k == 'ensures': end = r.check(e, names, end, line, 'postcondition_error')
    points = sorted(r.points)
    return ('counterexample' if points else 'proved'), points, bool(points) or r.exact, p.count, len(p.measures)

def check(ref):
    for p in sorted(pathlib.Path(ref).glob('*.gobra')):
        text = p.read_text()
        if 'decreases' not in text: continue
        want, ps = base.annotated(text), Parser(text)
        verdict, points, exact, loops, measures = judge(ps, ps.program()[0])
        same = bool(points) == bool(want) and all(any(l == m and k.startswith(w) for l, k in points) for m, w in want) and not any(k == KIND for _, k in points)
        print(f'{p.stem}: {"agrees" if same else "DISAGREES"}{"" if exact else " (searched, not decided)"} loops={loops} measures={measures} {points}')
        if not same: raise SystemExit(1)

def with_measures(r, text):
    """Add a measure, right or wrong, to the loops of a generated program."""
    out, every = [], r.random() < .75
    for line in text.split('\n'):
        m = re.match(r'(\t*)for (?:(\w+) := 0; )?(\w+) < (\d+)', line)
        if m and (every or r.random() < .6):
            v, n = m[3], int(m[4])
            e = r.choice([f'{n} - {v}'] * 5 + [f'{n - 1} - {v}', f'{n + 2} - {v}', f'{n - 2} - {v}', f'{n - 9} - {v}', f'{n - 9} - {v}', f'{v}', f'{v} - {n}', '3', f'{2 * n} - {v} - {v}'])
            out.append(f'{m[1]}decreases {e}')
        out.append(line)
    text = '\n'.join(out)
    if every and r.random() < .6: text = text.replace('\nfunc f(', '\ndecreases\nfunc f(')
    return text

def generate(seed):
    r, kept, counts, seen = random.Random(seed), [], {}, set()
    quota = {'proved': 50, KIND: 60, 'other': 20}
    while any(counts.get(k, 0) < n for k, n in quota.items()):
        try:
            text = with_measures(r, base.program(r))
            if 'decreases' not in text or text in seen: continue
            verdict, points, exact, loops, measures = decide(text)
        except (base.Unsupported, MemoryError): continue
        if not exact: continue
        k = 'proved' if not points else KIND if any(q == KIND for _, q in points) else 'other'
        if counts.get(k, 0) >= quota[k]: continue
        counts[k] = counts.get(k, 0) + 1; seen.add(text)
        kept.append({'source': text, 'verdict': verdict, 'points': points, 'measured': measures == loops})
    json.dump({'programs': kept}, sys.stdout, indent=1); print()

if __name__ == '__main__':
    if sys.argv[1] == 'check': check(sys.argv[2])
    else: generate(int(sys.argv[2]) if len(sys.argv) > 2 else 20261222)
