"""Points that the frozen oracles missed. They ran integers over -3..12, so a
failure that needs a larger or smaller value was not listed. This reruns the same
rules, without the verifier, over a wider range for the programs concerned.

It can only add points to programs that are already refuted. No verdict changes.
Usage: errata.py > errata.json
"""
import importlib.util, json, pathlib, sys
here = pathlib.Path(__file__).parent
spec = importlib.util.spec_from_file_location('termination_oracle', here / 'termination_oracle.py')
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
WIDER = {('loop_oracle', 6): (-3, 18), ('loop_oracle', 57): (-6, 16), ('loop_oracle', 63): (-7, 15), ('loop_oracle', 140): (-7, 15), ('termination_oracle', 15): (-6, 16)}
out = []
for (name, i), box in WIDER.items():
    p = json.load(open(here / f'{name}.json'))['programs'][i]
    assert p['verdict'] == 'counterexample'
    T.base.BOX = range(*box)
    q = T.Parser(p['source']); fn, = q.program()
    points = [list(x) for x in (T.judge(q, fn)[1] if name.startswith('term') else sorted(T.base.execute(fn, True).points))]
    assert all(x in points for x in p['points'])
    added = [x for x in points if x not in p['points']]
    assert added, (name, i)
    out.append({'oracle': name + '.json', 'program': i, 'integers': list(box), 'points': added})
json.dump(out, sys.stdout, indent=1); print()
