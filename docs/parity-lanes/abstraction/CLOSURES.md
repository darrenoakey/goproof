# Closures: what upstream checks

From Gobra v26.09 (`d2c5af5`), read only. Encodings are in
`translator/encodings/closures/` (`ClosureSpecsEncoder.scala`,
`ClosureEncoding.scala`), typing in `frontend/info/implementation/typing/`
(`ExprTyping.scala:246` and `:1168-1192`, `StmtTyping.scala:379-485`,
`GhostMiscTyping.scala:98` and `:183-215`).

`f` is a function or a named literal, `f{p}` a specification: the contract of `f`
with the parameters `p` fixed, by position or by name.

| Construct | Checked | Known afterwards | Error and site |
|---|---|---|---|
| literal `spec func f(a) (r) { B }` | `B` against `spec`, once, from no permission but what `spec` gives; the captured variables are pointers it receives | the value implements `f{}` | as for a function, inside the literal |
| `c(a) as f{p}` | `c` implements `f{p}`; then the `requires` of `f` at `a` and `p` | its `ensures`; for a pure `f` also its body | `precondition_error:spec_not_implemented`, or `precondition_error:` and the reason, at the call |
| `c implements f{p}` | nothing: it is a condition | | |
| `proof c implements f{p} { B }` | from any state, with the `requires` of `f{p}`: `B`, then the `ensures` | `c` implements `f{p}`; nothing of `B` | `spec_implementation_post_error:assertion_error` or `:permission_error`, at the proof; errors in `B` at their site |
| `go c(a) as f{p}` | that `c` implements, and the `requires` | nothing; the `requires` is given up | `precondition_error:go_call_precondition_error` |

- **Only shared variables can be captured** (`ExprTyping.scala:246`), a type error
  otherwise. So a closure assigns nothing but memory. Running one never changes an
  unshared local, and a literal needs `acc(&x)` in its contract to read `x`.
- **"Implements" is an uninterpreted condition** on the value and the parameters.
  Copies of a value are equal, so they keep it.
- **A proof body runs any number of times.** Upstream puts it in a loop without an
  invariant, on a branch that ends. So it starts with no permission from outside,
  and what the function assigned before is forgotten if `B` assigns it.
- **A proof body holds one call**, `c(args) as g{..}` on the arguments of `f`, among
  `fold`, `unfold`, `assert` and the like, as in an implementation proof.
- **That call is found by its tree** (`StmtTyping.scala:401`): `S{1}.f(n)` is not the call
  for `S{x: 1}.f`. `reveal c(a)` counts. What `absSameTree` cannot compare is refused.
- **Hidden names** (`StmtTyping.scala:416-431`): an argument or result of `f` must not have
  the name of any identifier in `c` that means something outside the proof. Fields and
  methods count too, if something outside has their name.
- **`old` in the `ensures`** of a proof is the state at the start of the body
  (`Desugar.scala:4510-4525`).
- The type of `c` must be identical to that of `f{p}`; a named spec instance must
  name each parameter once.

## The encoding, for the lowering

`E` is `ClosureSpecsEncoder.scala`, `P` is `ClosureEncoding.scala`, `D` is `frontend/Desugar.scala`,
`G` is `GhostMiscTyping.scala`.

**A value of function type** is a term with nothing known of it (`P:36-42`).

- **A literal** and **the name of a function** are the result of a getter, `get_f(captured pointers)`
  or `get_f()`. It is known that the value implements `f{}`, which pointers it captured, and that it is
  not nil (`E:206-215`). Making one checks nothing and takes no permission.
- **The name of a literal inside it** is the closure that runs (`P:65-68`). Its contract may say `c === f`.
- **`x.m`** is `get_m(x)`, and nothing is known of it, not even `implements m{}`. For an interface `x` must
  not be nil, and the value is that of the method of its dynamic type (`MethodObjectEncoder.scala:39-93`).
- **nil** is a constant (`P:74-80`).

**What `c(a) as f{p}` requires** (`E:278-290`), each before the next:

1. If `f` captures nothing: `implements_f_K(c, p)`, where `K` is the set of the fixed parameters, not their
   values. `f{}` and `f{p}` are two conditions, and neither follows from the other. If `f` is a literal that captures
   variables: `c == get_f(captured(c))`, so `c` has to be a value of that very literal. A `proof` that some
   other `c` implements it does not help. Such a literal has no `f{p}` with parameters (`G:25-28`), a type error.
   Either one fails as `precondition_error:spec_not_implemented`.
2. The `requires` of `f`, with `a` and `p` merged in the order of the parameters (`E:221-230`).

**What it assumes**: the `ensures`, over the state from before the call. For a pure `f` also `result == body`
(`E:305`, `:310`). It has the measure of `f`, and is a call for the termination check. The callee of `as f` for a
declared `f` has no body, so there is no cycle through it; for a literal it has (`E:297-303`), so a literal that calls
itself needs a smaller measure.

**A captured variable** is in memory. The literal gets a pointer to it as a parameter, and `x` in its contract
and body is `*p` (`D:659-663`, `:3148`).

- **No permission moves when the literal is made.** `acc(&x)` stays with the function, and a call takes from it
  what the `requires` asks for and returns what the `ensures` gives.
- **At a call** `x` in the contract of `f` is the variable that `c` captured, not one that the caller
  sees under that name (`E:224-225`).
- **In the literal** the pointers are arbitrary. Nothing says that two of them differ, or what the
  function knew of `x`. Reading `x` without permission in the contract fails as
  `contract_not_well_formed:permission_error`.

**What `proof c implements f{p} { B }` shows** (`P:118-201`, `D:4430-4539`):

1. `c`, or the receiver in `x.m`, is evaluated once before (`D:4462-4500`), and so are the `p`.
2. The other parameters and the results are arbitrary. There is no permission from outside, but what is known
   of local variables stays, since `B` assigns none of them.
3. The `requires` of `f` is assumed. `old` in the `ensures` means the state here (`D:4517-4528`).
4. `B` runs. `return e` assigns the results.
5. The whole `ensures` is given up in one step (`P:145-151`). A failure is at the proof.
6. After it the state is the one from before, with `implements_f_K(c, p)`.

**Where Gobra proves too much.** Step 5 takes the `ensures` only (`D:4528`). For a pure `f` with a body, a caller
gets `result == body`, which no proof has shown. So with `pure func two() int { return 2 }`, a closure that
returns 3 "implements" `two`, and `c() as two == 2` is verified. A proof for a pure function with a body is
refused here (`controls/closure-pure-body.gobra`). In the corpus only specifications without a body are proved.
