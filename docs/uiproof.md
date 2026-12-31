# UIProof: checking UI behaviour at build time

[UIProof](https://github.com/darrenoakey/uiproof) is a companion project to
[GoProof](../README.md). It checks Given/When/Then statements about a user
interface while the application is being built, without starting a browser.

A scenario is checked against every order of events in a small, bounded model:
presses, replies, failures, late replies and repeats. It is not a script of one
order. If an order breaks a scenario, the build is refused and UIProof shows a
shortest sequence of events that causes it.

## How the two fit together

| Project | Checks |
|---|---|
| [GoProof](../README.md) | Contracts on individual Go functions, for every input the contract admits |
| [UIProof](https://github.com/darrenoakey/uiproof) | Sequences of UI events, for every order within stated bounds |

UIProof uses a pinned GoProof prerelease to prove the small Go rules underneath
its UI model. Its own explorer checks the sequences. GoProof does not check
them.

## What it does not show

- Anything beyond the bounds of the model.
- Layout, painting, focus, keyboard use or accessibility.
- That a real browser behaves as the model assumes. Browser conformance is a
  separate check, designed for UIProof's own CI and not for each application's
  build. That CI job is written but not running yet.

It does not replace browser tests.

## Status

UIProof is an experimental standalone toolkit, now [public under MIT](https://github.com/darrenoakey/uiproof).
The quickest demo uses Node.js 26 and checks the real Details dialog source
without running a browser. The separate Go build gate currently uses a
pinned checker on macOS ARM64. See the [public README](https://github.com/darrenoakey/uiproof#try-the-details-dialog)
for runnable commands and the limits of each check.

[Back to GoProof](../README.md)
