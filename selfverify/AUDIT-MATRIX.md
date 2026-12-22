# Self-verification audit matrix: arity and index slice

**Entry point used:** the real `goproof-native` binary, exactly as a user
installs it (`check -dir PKG`, `lock -dir PKG`), not an internal API. Every
verdict below came from that binary. Nothing was proved by a unit test that
calls the verifier's functions directly.

**What this matrix is.** One row per obligation, stating what was verified
and *how*, so no reader mistakes a green run for more than it is. The
contracts were authored **before** any production Go was touched
(`SPECS.md`, `REQUIREMENTS.md`).

## Obligations proved (all exit 0)

| ID | Function | Contract | Verified against | How |
|---|---|---|---|---|
| ARITY-1 | `ResultArity` | void/one/many/negative classify correctly | **Model** (faithful predicate copy) | `goproof-native check`, 12 VCs |
| ARITY-2 | `MayReadResult` | result slot readable only for arity 1 | **Model** | 2 VCs |
| ARITY-3 | `ResultCellCount` | void→0 cells, array→len, scalar→1 | **Model** | 9 VCs |
| ARITY-4 | `MoreThanOne` | >1 result rejected, never partially bound | **Model** | 2 VCs |
| INDEX-1 | `InBounds` | index names a real cell; no overflow in `k-lo` | **Model** | exact linear VCs + checked machine arithmetic |
| INDEX-2 | `CellFor` | bad index never fabricates a cell | **Model** | 2 VCs |
| VOID-1 | `BindDefineFromCall` | void call binds nothing | **Model** | 2 VCs |

## Wrong twins refuted (all counterexamples; proving any would be a soundness failure)

| ID | Mutation | Contract carried | Counterexample (exact) |
|---|---|---|---|
| ARITY-1-WRONG | two results treated as one | the genuine ARITY-1 contract | `n = 9223372036854775805` |
| ARITY-2-WRONG | void call's result readable | ARITY-2 | `kind = 0` |
| INDEX-1-WRONG | `<=` at upper bound admits `lo+n` | INDEX-1 | `k = 0, lo = 0, n = 0` |
| INDEX-2-WRONG | always claims a cell | INDEX-2 | `k = MinInt64, length = MaxInt64` |
| VOID-1-WRONG | void call claims bindable | VOID-1 | `hasResult = false` |

## Findings the lane produced against its own specs

The verifier refuted **two drafts of INDEX-1** before they were right. Both
refutations were correct and were defects in the authored spec, not the
verifier:

1. `k < lo+n` overflows int64 for large `lo` and `n`.
2. `k-lo` overflows for very negative `lo` **even inside an implication**,
   because evaluating the antecedent evaluates the subtraction. The
   antecedent is not a guard for the arithmetic within it.

The obligation now carries the real precondition
`0 <= lo && 0 <= n && lo+n <= MaxInt64`.

A third finding: the **first set of wrong twins was proved 4/5**, because
each twin only stated its own buggy behaviour. A wrong-twin contract must be
the *genuine* obligation, so wrong code violates it. That was a defect in
the authored tests, not the verifier, and is recorded here rather than hidden.

## The mapping gap — stated plainly

The functions above are a **faithful predicate-level extraction** of the
verifier's call-lowering logic. They are *not* the lowering code itself. A
green result here means: the verifier correctly decides these arithmetic and
classification properties. It does **not** mean the verifier's own
`raw_array_local.go` was proved correct. The void-call nil dereference that
motivated this slice was found by a crash and fixed by a guard; the model
captures the guard's *intent*, not its every call site. Closing that gap needs
either extracting the lowering code into contract-bearing functions or a
separate semantic cross-check; neither is claimed here.

## Trusted components (not verified by this lane)

The verifier cannot certify its own soundness by returning green. These
remain trusted: the **SAT backend** (Gini v1.0.4), the **bit-vector and exact
linear encoders**, the **frontend extractor** (`go/types`, the raw scanner,
contract parser), the **contract semantics** themselves, and the **verdict
plumbing** that maps a solver result to proved/counterexample. A SAT result is
checked for assignment consistency before it is reported, but that check is
in the same trusted code. No external or independent checker was used.

## Scope and limits

- Slice covers **result arity and index** for scalar and fixed-array calls.
  Parser/type-state coverage, diagnostic/source-location mapping, obligation
  preservation, and emitter-boundary coverage are **not yet** exercised.
- A bare `switch` statement is unsupported (fail-closed); the spec was
  rewritten as `if`/`else if`. This is a real coverage gap, not a bug.
- Arrays matrix (separate thread): 1/6 matched, 5 unsupported, no crash.
- No JVM, cgo or external solver anywhere in this path.
