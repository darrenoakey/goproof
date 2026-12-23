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
