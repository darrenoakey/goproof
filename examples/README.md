# Native GoProof examples

Use the [pinned native prerelease](../docs/INSTALL.md). Run these commands
from this `examples/` directory in a checkout of the matching release tag.

| Example | Expected outcome | Command |
|---|---|---|
| [`timeout/fixed`](timeout/fixed) | Proves the checked conversion contracts | `goproof-native -dir timeout/fixed` |
| [`timeout/broken`](timeout/broken) | Counterexample for integer overflow | `goproof-native -dir timeout/broken` |
| [`native-ranking`](native-ranking) | Proves ranking and preservation of two scalar scores | `goproof-native -dir native-ranking` |
| [`ranking`](ranking) | Refuses the full slice-based ranking as unsupported | `goproof-native -dir ranking` |

See [the native preview guide](../docs/NATIVE.md) for proof boundaries and
exit codes. The preview is not a production gate.
