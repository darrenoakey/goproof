# Examples

Each directory is a standalone Go module. All of them are generic and synthetic.

| Example | Shows | Run |
|---|---|---|
| [`timeout/`](timeout) | the same contract rejecting a broken timeout conversion (overflow) and proving the fixed one | `timeout/run.sh` |
| [`ranking/`](ranking) | top-k ranking: a full permutation proof with loops, invariants and a helper | `goproof check -dir ranking` |
| [`samples/wrong`](samples/wrong) | a deliberately wrong implementation, rejected with the failing postcondition | `goproof check -dir samples/wrong` |
| [`samples/missing`](samples/missing) | a function that lost its obligation marker, caught before proving | `goproof check -dir samples/missing` |
| [`samples/trusted`](samples/trusted) | a proof that relies on a declared, reported assumption | `goproof check -dir samples/trusted` |
| [`samples/unsupported`](samples/unsupported) | a generic function, refused with the reason | `goproof check -dir samples/unsupported` |
| [`ci/goproof.yml`](ci/goproof.yml) | a GitHub Actions job to copy into your repository (not run here) | — |

Recorded output for each example is in [docs/OUTPUTS.md](../docs/OUTPUTS.md).
