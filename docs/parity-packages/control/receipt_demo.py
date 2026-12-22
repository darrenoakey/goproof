"""A small counterexample to pairing a decision with inputs it was not made from. See RECEIPTS.md.

It offers a consumer one correct bundle and ten that must be refused, and exits 0 only if every single case comes out as
expected, for the expected reason. It needs no build, no verifier and no oracle: a "decision" is the input's length.

Usage: python3 -I receipt_demo.py        (works in its own temporary directory)
"""
import hashlib, json, os, pathlib, sys, tempfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, indent=1, sort_keys=True) + '\n').encode()


def sync_dir(d):
    fd = os.open(d, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def replace(path, data):
    tmp = path.with_name(path.name + '.tmp')
    with open(tmp, 'wb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)
    sync_dir(path.parent)


def receipt_path(bundle):
    return bundle.with_name(bundle.name + '.receipt')


def describe(inputs, options, decider):
    """What a bundle is about: the ordered inputs, the options and the tool that decided them."""
    return {'inputs': [[label, sha(data)] for label, data in inputs], 'input_count': len(inputs),
            'options_sha256': sha(encode(options)), 'decider_sha256': sha(decider)}


def stage(bundle, inputs, options, decider, stop_at=None):
    """Withdraw the old receipt, decide, replace the bundle, and write the new receipt last: that is the commit point.
    stop_at imitates a kill at that point."""
    receipt_path(bundle).unlink(missing_ok=True)
    sync_dir(bundle.parent)
    if stop_at == 'started':
        return
    decisions = [[label, sha(data), 'len=%d' % len(data)] for label, data in inputs]
    blob = encode(decisions)
    replace(bundle, blob)
    if stop_at == 'before receipt':
        return
    replace(receipt_path(bundle), encode(dict(describe(inputs, options, decider),
                                              decision_count=len(decisions), bundle_sha256=sha(blob))))


def consume(bundle, inputs, options, decider):
    """('decided', decisions) or ('undecided', why). The caller passes the inputs, options and decider as they are now."""
    try:
        receipt = json.loads(receipt_path(bundle).read_bytes())
        blob = bundle.read_bytes()
    except (OSError, ValueError):
        return 'undecided', 'no readable receipt and bundle'
    if not isinstance(receipt, dict):
        return 'undecided', 'no readable receipt and bundle'
    now = describe(inputs, options, decider)
    for field in ('input_count', 'inputs', 'options_sha256', 'decider_sha256'):
        if receipt.get(field) != now[field]:
            return 'undecided', field + ' differs'
    if receipt.get('bundle_sha256') != sha(blob):
        return 'undecided', 'bundle_sha256 differs'
    try:
        decisions = json.loads(blob)
        about = [[label, digest] for label, digest, _ in decisions]
    except (ValueError, TypeError):
        return 'undecided', 'bundle unreadable'
    if len(decisions) != receipt.get('decision_count') or len(decisions) != len(inputs):
        return 'undecided', 'decision count differs'
    if about != now['inputs']:
        return 'undecided', 'decisions are about other inputs'
    return 'decided', [d for _, _, d in decisions]


def main():
    a, b, changed = ('a', b'xx'), ('b', b'yyyy'), ('b', b'zzzz')   # changed has b's label and length, not its bytes
    inputs, options, decider = [a, b], {'integers': 'unbounded'}, b'decider 1'
    passed = accepted = refused = 0

    def check(name, bundle, want, now=inputs, opts=options, tool=decider):
        nonlocal passed, accepted, refused
        got = consume(bundle, now, opts, tool)
        accepted += got[0] == 'decided'
        refused += got[0] == 'undecided'
        passed += got == want
        print('%-5s %-28s %s: %s' % ('ok' if got == want else 'WRONG', name, got[0], got[1]))

    def no(why):
        return 'undecided', why

    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        good = d / 'good.json'
        stage(good, inputs, options, decider)
        check('correct', good, ('decided', ['len=2', 'len=4']))
        check('input changed', good, no('inputs differs'), now=[a, changed])
        check('inputs reordered', good, no('inputs differs'), now=[b, a])
        check('input added', good, no('input_count differs'), now=[a, b, ('c', b'')])
        check('options changed', good, no('options_sha256 differs'), opts={'integers': 'int32'})
        check('decider changed', good, no('decider_sha256 differs'), tool=b'decider 2')

        # Interrupted reruns over a good bundle. The inputs have not changed, and the old bundle is still not used.
        for point in ('started', 'before receipt'):
            again = d / (point.replace(' ', '-') + '.json')
            stage(again, inputs, options, decider)
            stage(again, inputs, options, decider, stop_at=point)
            check('killed: ' + point, again, no('no readable receipt and bundle'))

        # Bundles edited after the fact.
        cut = d / 'cut.json'
        stage(cut, inputs, options, decider)
        cut.write_bytes(cut.read_bytes()[:20])
        check('bundle truncated', cut, no('bundle_sha256 differs'))

        # Receipts that vouch for bad contents, as a faulty stage might write: the contents are still checked.
        def forge(name, decisions):
            path, blob = d / name, encode(decisions)
            replace(path, blob)
            replace(receipt_path(path), encode(dict(describe(inputs, options, decider),
                                                    decision_count=len(decisions), bundle_sha256=sha(blob))))
            return path
        first = ['a', sha(a[1]), 'len=2']
        check('one decision missing', forge('short.json', [first]), no('decision count differs'))
        check('old decision topped up', forge('topped.json', [first, ['b', sha(changed[1]), 'len=4']]),
              no('decisions are about other inputs'))
    print('accepted %d refused %d as expected %d' % (accepted, refused, passed))
    return 0 if (accepted, refused, passed) == (1, 10, 11) else 1


if __name__ == '__main__':
    sys.exit(main())
