# Receipt protocol: no decision is paired with inputs it was not made from

**Status: written, not run.** The control-flow oracle writes receipts and
`TestControlProgramsAgreeWithOracle` requires them, but neither has been
compiled or run since that change, nor has `receipt_demo.py`.

Two stages of the control-flow oracle were interrupted on a loaded host. One
left `programs.json` empty. The other left a `decisions.json` from an earlier
run beside regenerated programs. Both were noticed by hand. This protocol makes
the check a rule for every stage that writes a **decision bundle**: a file of
decisions about inputs, such as an oracle's verdicts or a survey.

## What the stage does

1. Remove the old receipt, before deciding anything. From here until step 4
   there is no usable bundle, whatever is still on disk.
2. Decide every input. Never read, extend or copy an earlier bundle.
3. Write the bundle to a temporary file in the same directory, fsync it, and
   rename it into place.
4. Write `<name>.receipt` the same way, last. This is the commit point.

Each decision names its input by label and sha256. The receipt holds:

- the ordered list of inputs, by label and sha256, and their count;
- the sha256 of the options;
- the sha256 of the decider, meaning the tool that made the decisions;
- the number of decisions written;
- the sha256 of the bundle's bytes.

## What the consumer does

Before it uses any decision, the consumer computes the inputs, options and
decider digests itself from what is there now. It then requires that:

1. the receipt and the bundle can both be read;
2. the input count, ordered input digests, options digest and decider digest
   all equal the receipt's;
3. the bundle's bytes have the digest in the receipt;
4. there are as many decisions as the receipt says, and as many as inputs;
5. each decision names the input at its position, by label and sha256.

If any of these fails, the result is **undecided**, with the reason. There is
no fallback to an earlier bundle and no partial result.

An interrupted rerun therefore leaves nothing usable, even when its inputs had
not changed. That costs a rerun, and it is deliberate.

## What it does not cover

The digests catch accidents, not forgery: anyone who can write the files can
write a matching receipt. The protocol also says nothing about whether a
decision is right, only which inputs, options and tool it came from. Two stages
writing the same bundle at once are not handled; run one at a time.

## The synthetic counterexample

`receipt_demo.py` builds a two-input bundle and offers a consumer eleven cases.
One must be accepted, the correct bundle. Ten must be refused:

- an input changed, inputs reordered, an input added;
- the options changed, the decider changed;
- a rerun killed at the start, a rerun killed before its receipt;
- a truncated bundle, a missing decision, an old decision topped up.

Every case must give the expected answer for the expected reason. The expected
last line is `accepted 1 refused 10 as expected 11`, with exit status 0.

Run it once in a quiet window: `python3 -I receipt_demo.py`.

## In the control-flow oracle

`control_oracle.py decide PROGRAMS DECISIONS` is the stage. An input is one
program: its label is its position, its digest the sha256 of its JSON with
sorted keys and no spaces. The oracle has no options, so their digest is that
of `{}`. The decider is the script itself. `consumeDecisions` in
`internal/nativegobra/decision_receipt_test.go` is the consumer.

`oracle/decisions.json` has no receipt and does not belong to the current
`programs.json`. The test therefore fails, saying so, and uses none of it. It
still compares each package with its single-file twin. The checks that never
used the oracle are unaffected.

## Verifying it, once the hold is lifted

    scripts/check-control-flow.sh code
    scripts/check-control-flow.sh oracle

`code` compiles and runs everything that does not need the oracle; it changes no
tracked file. `oracle` decides the 75 programs again, which replaces
`decisions.json` and writes its receipt, then runs the test that needs them. Run
it only after `code` passes. Each step is stopped after five minutes.

The protocol changes no verifier or solver code, parity total, test label or
CI.
