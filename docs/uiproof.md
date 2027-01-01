# UIProof: checking UI behaviour at build time

[UIProof](https://github.com/darrenoakey/uiproof) is a companion project to
[GoProof](../README.md). It checks Given/When/Then statements about a user
interface at build time. Its native checker executes selected committed
JavaScript functions under a checked document and storage model, without
Node.js, Playwright, a browser or an application server.

A scenario is checked against every order of events in a small, bounded model:
presses, replies, failures, late replies and repeats. It is not a script of one
order. If an order breaks a scenario, the build is refused and UIProof shows a
shortest sequence of events that causes it.

## How the two fit together

| Project | Checks |
|---|---|
| [GoProof](../README.md) | Contracts on individual Go functions, for every input the contract admits |
| [UIProof](https://github.com/darrenoakey/uiproof) | Sequences of UI events, for every order within stated bounds |

The separate Go transition demonstration uses a pinned GoProof prerelease to
prove its small scalar transition rules. UIProof's explorer checks the bounded
event sequences; GoProof does not check those sequences. The native JavaScript
source checker does not require GoProof.

## What it does not show

- Anything beyond the bounds of the model.
- Physical layout and paint, real browser focus and keyboard behaviour, or
  accessibility.
- That a real browser behaves as the model assumes. UIProof's separate
  [producer browser conformance lane](https://github.com/darrenoakey/uiproof/blob/main/conformance/README.md)
  uses Node.js, pinned Playwright and matching browser engines to check its
  model. These are not dependencies or fallbacks of the native consumer.

It does not replace browser tests.

## Status

UIProof is an experimental standalone toolkit, now [public under MIT](https://github.com/darrenoakey/uiproof).
Start with the [native Details dialog quickstart](https://github.com/darrenoakey/uiproof#quickstart-prove-a-real-details-dialog-with-the-native-checker).
It checks real committed dialog source using a frozen, independently qualified
v0.1.0-native.2 binary, fixture and proof pin with fixed digests. It needs Git,
curl and a SHA-256 utility on a supported macOS or Linux architecture, but no
Go build, Node.js, Playwright, browser or server. The demo is not a moving
version pin: for a new application, choose a qualified release and an independently
reviewed matching proof pin.

The separate Go session build gate currently uses a pinned GoProof checker
on macOS ARM64. The original Node.js producer reference and browser
conformance are separate from the native consumer quickstart.

[Back to GoProof](../README.md)
