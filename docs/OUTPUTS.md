# Sample outputs

> These are preserved v0.1.0 JVM observations, not native output. See the
> [native preview](NATIVE.md) for the current examples.

Every block below is the verbatim output of a real run, made with
[`scripts/sample-outputs.sh`](../scripts/sample-outputs.sh) on macOS (Apple silicon) with the pinned toolchain.
The last line of each block (exit status and wall time) was added by the script. Proof times depend on the machine and its load.

```text
$ goproof version
goproof v0.1.0
toolchain gobra-v26.09_jre-21.0.13.1_2_z3-4.16.0
  Gobra v26.09  ghcr.io/viperproject/gobra@sha256:5e96431b06c2e6209aa767df9153bb4cf8b2620598598f1d7d3f3a74c09c14f9 (source revision d2c5af5450540c502855e53f4a5af1ba7630c41f)
  Eclipse Temurin JRE 21.0.13.1+2
  Z3 4.16.0
platform darwin/arm64 (supported)
```

## Bad and fixed implementations of one contract

[`examples/timeout/run.sh`](../examples/timeout/run.sh) checks the same timeout contract against [`broken/`](../examples/timeout/broken) and [`fixed/`](../examples/timeout/fixed). Recorded with [`scripts/record.py`](../scripts/record.py) into [`assets/timeout.cast`](assets/timeout.cast): 54.1 s wall, exit 0.

```text
$ bash timeout/run.sh
$ goproof check -dir broken
goproof timeout darwin/arm64 tags="" precision=changed mode=enforce
  not-proved TIMEOUT        Timeout      cache=off    28.9s verification: contract not established (investigate; not by itself a bug)
      timeout.go:18:9: Expression may cause integer overflow. | Expression time.Duration(int64(time.Duration(seconds)) * int64(time.Second)) might cause integer overflow.
  verdict=not-proved audit=0.63s prove=28.9s total=30.6s hits=0 misses=1

$ goproof check -dir fixed
goproof timeout darwin/arm64 tags="" precision=changed mode=enforce
  proved     TIMEOUT        Timeout      cache=off    22.7s 
  verdict=proved audit=0.10s prove=22.7s total=23.3s hits=0 misses=1

as expected: broken/ rejected, fixed/ proved
```

## Proof success: top-k ranking

[`examples/ranking`](../examples/ranking) proves that `Rank` returns a permutation of all indices whose first `k` entries are the `k` highest scores in non-increasing order, for every input slice and every `0 <= k <= len`. The helper `argmax` is proved on its own and `Rank` is proved against `argmax`'s contract.

```text
$ goproof check -dir ranking
goproof topk darwin/arm64 tags="" precision=changed mode=enforce
  proved     TOPK-ARGMAX    argmax       cache=off    68.0s 
  proved     TOPK-RANK      Rank         cache=off    68.0s 
  verdict=proved audit=0.13s prove=68.0s total=68.8s hits=0 misses=2
(exit 0, wall 69s)
```

## Deliberately wrong implementation

[`examples/samples/wrong`](../examples/samples/wrong) clamps values above the range to `lo` instead of `hi`. GoProof names the postcondition that fails and its line. Exit status 1.

```text
$ goproof check -dir samples/wrong
goproof clamp darwin/arm64 tags="" precision=changed mode=enforce
  not-proved CLAMP          Clamp        cache=off    12.6s verification: contract not established (investigate; not by itself a bug)
      clamp.go:12:9: Postcondition might not hold. | Assertion v > hi ==> r == hi might not hold.
  verdict=not-proved audit=0.08s prove=12.6s total=13.1s hits=0 misses=1
(exit 1, wall 14s)
```

## Missing obligation

[`examples/samples/missing`](../examples/samples/missing) is correct code whose `goproof:obligation` marker was deleted. The audit catches the gap before any prover runs, so a renamed or unmarked function can never count as "proved". Exit status 1.

```text
$ goproof check -dir samples/missing
goproof clamp darwin/arm64 tags="" precision=changed mode=enforce
  FINDING missing-obligation CLAMP Clamp: function has no `goproof:obligation CLAMP` marker
  error      CLAMP          Clamp        cache=off     0.0s audit: missing-obligation
  verdict=audit-failed audit=0.03s prove=0.0s total=0.0s hits=0 misses=0
(exit 1, wall 1s)
```

## Trusted boundary

[`examples/samples/trusted`](../examples/samples/trusted) proves `Remaining` against a *trusted* contract for `Used`, which reads state the prover cannot see. The verdict is `proved`, and the `ASSUMED` line states exactly what was trusted. Every report lists every assumption.

```text
$ goproof check -dir samples/trusted
goproof quota darwin/arm64 tags="" precision=changed mode=enforce
  proved     QUOTA-REMAINING Remaining    cache=off    15.2s 
  ASSUMED    Used: reads an external counter; trusted to never be negative
  verdict=proved audit=0.03s prove=15.2s total=15.6s hits=0 misses=1
(exit 0, wall 15s)
```

## Unsupported construct

[`examples/samples/unsupported`](../examples/samples/unsupported) uses a generic function. GoProof refuses the package with the reason (exit status 2) rather than skipping the function.

```text
$ goproof check -dir samples/unsupported
goproof: unsupported: generic function Max
(exit 2, wall 0s)
```

## Reading a report

| Field | Meaning |
|---|---|
| `proved` | Gobra established the contract for every input allowed by the preconditions, within the [soundness boundaries](SOUNDNESS.md). |
| `not-proved` | The contract was not established. Read the message: it can be a real bug, a missing loop invariant, or a contract that is too strong. |
| `timeout` / `deferred` | The prover ran out of time, or load backpressure stopped it from starting. This is never a verdict and is never cached. |
| `error` | Staging, parse or type error, an audit failure, or a refused construct. The prover did not establish anything. |
| `FINDING` | A structural problem with the spec (missing, unregistered or changed since lock), found before proving. |
| `ASSUMED` | A contract that was trusted, not proved. |
| `cache=hit` | The same obligation with byte-identical inputs and the same toolchain was proved before. |
