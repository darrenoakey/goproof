# Examples

Each directory is a standalone Go module. All of them are generic and synthetic.

## Native preview

Run these from this `examples/` directory using the [explicit native
prerelease pin](../README.md#install-the-all-go-preview):

| Example | Expected outcome | Run |
|---|---|---|
| [`timeout/fixed`](timeout/fixed) | All timeout conversion obligations proved | `goproof-native -dir timeout/fixed` |
| [`timeout/broken`](timeout/broken) | Counterexample for integer overflow | `goproof-native -dir timeout/broken` |
| [`native-ranking`](native-ranking) | Two-score ranking and value preservation proved | `goproof-native -dir native-ranking` |
| [`ranking`](ranking) | Full slice-based ranking refused as unsupported | `goproof-native -dir ranking` |

## Historical JVM-backed v0.1.0 examples

The commands below are retained for reproducing old results only. Do not use
them or the archived CI workflow as native onboarding.

| Example | Shows | Run |
|---|---|---|
| [`timeout/`](timeout) | the same contract rejecting a broken timeout conversion (overflow) and proving the fixed one | `timeout/run.sh` |
| [`ranking/`](ranking) | top-k ranking: a full permutation proof with loops, invariants and a helper | `goproof check -dir ranking` |
| [`samples/wrong`](samples/wrong) | a deliberately wrong implementation, rejected with the failing postcondition | `goproof check -dir samples/wrong` |
| [`samples/missing`](samples/missing) | a function that lost its obligation marker, caught before proving | `goproof check -dir samples/missing` |
| [`samples/trusted`](samples/trusted) | a proof that relies on a declared, reported assumption | `goproof check -dir samples/trusted` |
| [`samples/unsupported`](samples/unsupported) | a generic function, refused with the reason | `goproof check -dir samples/unsupported` |
| [`ci/goproof.yml`](ci/goproof.yml) | an archived v0.1.0 GitHub Actions example | — |

Recorded output for each example is in [docs/OUTPUTS.md](../docs/OUTPUTS.md).
