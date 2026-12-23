# Hyper properties without a product program: the design of requests 17 and 18

Design only: no code is here, and nothing was run. `U:` is `src/main/scala/viper/gobra/` of upstream `d2c5af5`, `SIF` is
`U:translator/transformers/hyper/SIFLowGuardTransformer.scala`, `T:` is `src/test/resources/regressions` of that checkout, and
`REQ` is `REQUESTS.md` next to this file.

The three readings below are **models of what Gobra does**, each tied to the lines it rests on. None of them is Gobra's encoding.

## 0. What upstream does, once

Each reading is an answer to one question: *what does `low(e)` mean in a product of two runs?* So the rules of `SIF` come first.

| Fact | Where |
|---|---|
| `low(e)` is typed as a Boolean expression and its argument as an expression; `lowContext` is Boolean; `rel(e, i)` has the type of `e` | `U:frontend/info/implementation/typing/ghost/GhostExprTyping.scala:131-135`, `:313-314` |
| `rel` is a type error unless the mode is `extended` and the experimental flag is set, and also if `i` is not 0 or 1 | `GhostExprTyping.scala:133-135` |
| `low(e)` becomes the Viper node `SIFLowExp(e)`, `lowContext` becomes `SIFLowEventExp()`, `rel(e, i)` becomes `SIFRelExp(e, i)` | `U:translator/encodings/typeless/AssertionEncoding.scala:81-86` |
| In a product assertion, in either polarity, `low(e)` is read as `e1 == e2` | `SIF:247`, `:315-317` |
| A subexpression with no `low`, no `rel` and no relational predicate in it is read as `e1 && e2` | `SIF:244-245`, `:233`, `:240` |
| `lowContext` is `true`, in the product and in each run | `SIF:248`, `:343-344` |
| `rel(e, 0)` is `e1`; `rel(e, 1)` is `e2` | `SIF:249-250` |
| A predicate whose body mentions `low`, `rel` or a relational predicate is **relational**: it keeps a copy per run and gets a third copy, a function `PF` over the arguments of both runs whose body is the product reading of its body; every use in a product assertion is `PF(args1, args2)` | `SIF:166-199`, `:100-119`, `:259-264` |
| Quantifiers are over the variables of both runs | `SIF:266-271` |
| The mode comes from `##(..)` in the verified package's own files only; the default is `off` | `U:Gobra.scala:216`, `:273-294`; `U:frontend/Config.scala:73`, `:311` |
| Mode `off`: `low` and `lowContext` in a member with proof obligations (a method or function with a body; anything else) are a `ConsistencyError`; in a member without one they are removed silently. `rel` is always an error | `SIF:497-527`, `:507-508`, `:498-502`, `:518-522` |
| Mode `on`: every `if` **asserts** that its condition is low; every loop has `cond1 == cond2` as its **first invariant** | `SIF:451-459`, `:461-466` |
| Mode `on`: every method, function, predicate, field and domain of the program is transformed | `SIF:25-49` |
| Mode `on`: a function whose preconditions are all pure is **not** duplicated, nor is a major-only one; every other function has one copy per run | `SIF:200-202`, `:76-78` |
| Mode `on`: a method that is not major-only has the arguments and results of both runs, and its pres and posts are product assertions | `SIF:62-71` |
| Mode `on`: a method call is one call with the arguments of both runs | `SIF:438-442` |
| Mode `extended`: Viper's `SIFPlugin` is used and the transformer above is not; so branches are free | `U:translator/Translator.scala:40-43`; `U:backend/ViperBackends.scala:35-37`; `SIF:651` |
| A `refute P` statement succeeds when `P` has no model; failing is `refute_error`, and a refutation that holds is `refutation_true_error` | `AssertionEncoding.scala:128`; `U:reporting/VerifierError.scala:200-205`; `U:reporting/DefaultErrorBackTranslator.scala:50-51`, `:136-137` |

## 1. The three readings

| Reading | Group in `REQ` | `low(e)` assumed | `low(e)` to prove | May | Never |
|---|---|---|---|---|---|
| **17** | B (2 files) | `true` | `true` | refute | prove |
| **18** | C (2 files, 3 with the second rule) | a fresh unknown Boolean; the same unknown for the same *term* | the same unknown | prove | refute |
| product | D (8 files) | `e1 == e2` | `e1 == e2` | both | neither |

Below, **17** is the reading of group B and **18** the reading of group C, as in `REQ`.

## 2. Reading 17: `low` is true, and it may only refute

### 2.1 Why it is sound as a refutation

`SIF:247` reads `low(e)` as `e1 == e2` in every product assertion. Consider the state of the product in which run 1 and run 2 are
equal. In that state `e1 == e2` is `true` for every `e`, so every `low(e)` is `true`, and the product obligation `P1 && P2 -> Q1 && Q2`
is the ordinary obligation `P -> Q`. So that state is a **model of reading 17**: reading 17 is the ordinary program, with every `low`
replaced by `true`.

Consequently, a counterexample under reading 17 is a counterexample of the product, since it is a state of the product in which the
obligation fails. That is why 17 may **refute**. It may not prove: the product has states in which the runs differ, and reading 17
says nothing about them.

### 2.2 The counterexample does not need a low branch condition

Reading 17 verifies the ordinary program: one run, no duplicated variables, no asserted condition. Upstream's product asserts
`cond1 == cond2` at an `if` (`SIF:453`) only because it has two runs that may differ. In the state of 2.1 they do not differ, so that
assertion holds by itself and adds nothing. So under 17 a branch on a value that is not low costs nothing, which is what
`000991-2.gobra` needs: `ghost if low(t) { assert false }` fails under 17 with `assert_error` at line 11, exactly where the file
expects it (`T:issues/000991-2.gobra:9-11`). Under the product it would not fail, because `low(t)` as `t1 == t2` holds there.

### 2.3 What `declassify-simple1` needs

Its two errors are `precondition_error` at lines 109 and 122 (`T:features/hyper_properties/declassify-simple1.gobra:108`,
`:121`). Both are failures of a precondition that mentions no `low`: line 109 calls `Declassify` with a tag `t` that is not the MAC
of `m1`, and line 122 calls `Send` with `0` instead of `t` (`:50-53`, `:63-64`). So under 17 the two errors are the ordinary ones,
and the file needs only that the members with a `low` in their contract, `Send` (`:50-53`) and `Declassify` (`:63-68`), are **assumed**
as stated, with `low := true`. Both are bodyless `func`s with `ghost` parameters, not `pure func`s, so native has no body to read.
As `REQ` 17 says, it also needs r17 and r30 of `KEYS.md`.

### 2.4 The error id and position, for the integrator

Under 17 the id and position are those of the ordinary program, since it is the ordinary program.

For comparison, in the **product** a non-low condition of an `if` fails as an `assert_error` at the `if`, because `SIF:453` is an
`Assert` with the position of the `if`, and a failing `Assert` is an `assert_error` at its position
(`DefaultErrorBackTranslator.scala:134-135`). A non-low loop condition fails as a `forLoop_error` at the `for`, because it is an
invariant (`SIF:464`; `DefaultErrorBackTranslator.scala:132-133`). There is no dedicated low-guard error id.

## 3. Reading 18: `low` is a fresh unknown, and it may only prove

### 3.1 Why it is sound as a proof

Reading 18 assumes nothing about `low`: each `low(e)` is a Boolean that the verifier may choose. A proof under 18 holds for **every**
choice of those Booleans. Among those choices are the ones of the product, in which `low(e)` is `e1 == e2`. So a proof under 18
implies the product obligation, and that is why 18 may **prove**. It may not refute: a counterexample under 18 may use a choice of the
unknowns that no pair of runs produces, so it is not a counterexample of the product.

### 3.2 In mode `on`, only a function without `if`, `switch` or loop

The product asserts the lowness of each branch condition (`SIF:453`, `:464`). Reading 18 does not, so a function with a branch could
have, under 18, a counterexample-free proof that the product does not have. Hence the restriction of `REQ` 18: a function with `if`,
`switch` or a loop is **undecided** under 18, never proved. Both group C files qualify: `major-predicate-simple01.gobra` and
`000850.gobra` have no branch.

### 3.3 Where `low` stands in the two files

`major-predicate-simple01.gobra` has `assume low(x)` at line 22 and no `low` in a proof obligation. `000850.gobra` has
`ensures low(x) == low(res)` at line 8, which is a proof obligation, and it is the next section.

`000883.gobra`, the third file of the group, is the one that shows 18 proves nothing about `low` itself: `low` stands in the
**body** of two of its predicates, as a proof obligation, not only in assumptions. Section 3.5 goes through it obligation by
obligation.

### 3.4 The second rule: the same term shares the unknown

In `000850.gobra`, `test` returns `x`, and the postcondition is `low(x) == low(res)`. In the product this is
`(x1 == x2) == (res1 == res2)`, which holds because `res == x` in both runs. Under 18 with a fresh unknown per evaluation it would
be `u_x == u_res`, two independent Booleans, which fails. So the unknown is **per term**: `low(x)` and `low(res)` are equal whenever
`x` and `res` are the same term, which they are here since `res` is `x`. The rule is about the *term* written, not about terms equal on
a path: two terms that are equal in this run may differ in the other, and the product does not identify them.

### 3.5 A `low` in the body of a predicate: the rule, and 000883 obligation by obligation

`000883.gobra` has `pred IsLow(x int) { low(x) && x >= 0 }` (`:9-11`) and `requires unfolding Mem(x) in low(*x)` (`:24`). The
predicate body is evaluated under 18 with the same rule: `low(x)` in the body is the unknown of the term `x`, and `low(*x)` in the
contract is the unknown of the term `*x`.

A predicate whose body mentions `low` is **relational** upstream (`SIF:166-169`, `:187-203`), and a predicate whose body mentions a
relational predicate is relational too (`SIF:197-198`). In 000883 that makes `IsLow` relational directly, `Pred21` relational directly
(`low(b[0])` at `:34`) and `Byte1` relational by propagation (`:33`). Upstream gives each of them a third copy, a function
`PF(b₁, b₂)` whose body is the product reading of the body under both accesses (`SIF:100-119`). The rule of 18 for such a predicate is
the same sentence as for every other member: **`low(t)` in the body is the unknown of the term `t`, in the body as the predicate
states it, and the predicate's own definition is assumed only as that.** Nothing of the product is kept, because the product's
reading of the body (`b[0]₁ == b[0]₂`) is one choice of the unknown, and a choice is exactly what 18 may not make.

 Obligation by obligation, under 18:

| Member | `low` is | What must hold | Why it does |
|---|---|---|---|
| `IsLow` (`:9-11`) | in the body: `u_x` | the definition, for every `u_x` | it is a definition, not a proof: it is assumed wherever `IsLow(x)` is assumed |
| `test1` (`:13-16`) | assumed (`IsLow(x)`) | `x >= 0` | `IsLow(x)` is `u_x && x >= 0`, so `x >= 0` follows for every `u_x` |
| `test2` (`:23-25`) | assumed (`u_{*x}`) | nothing, no body | — |
| `Pred21` (`:32-34`) | in the body: `u_{b[0]}` | the definition, for every `u_{b[0]}` | as for `IsLow`: it is a definition. Under the product its `PF` would state `b[0]₁ == b[0]₂`; under 18 it states `u_{b[0]}`, which is weaker for the prover and is never assumed to be `true` |

The last row is the one that 18 must get right, and the reason 000883 is the control against a false proof: under 18 **no file can
prove `low(e)` for any `e`**, since the unknown is free. So a reading of 18 that ever read `low` as `true` in a body would prove
`Pred21` by `true`, and would also prove `adts-simple01.gobra` (`ensures low(res)`, `:17`), which the product proves only with two runs.
If native proves `Pred21` by anything but its definition, 18 has collapsed into 17.

## 4. Where the two readings could mix, and what forbids it

Upstream has one reading for the whole program, because `program` transforms every member (`SIF:25-49`). The two readings exist
only in native, as two encodings; so mixing is a native risk. The rule that forbids every mixing is one sentence:

**The reading is a property of the whole load, chosen once, from the root package alone; every imported member is read with it.**

It is the rule that upstream applies to the mode itself: `Gobra.scala:274` reads `##(..)` from the verified package only, and the
imported files are typed under that mode (`raw_fe_hyper.go:94-98` states it for the refusal).

| # | Place | The mixing | Why one reading forbids it |
|---|---|---|---|
| 1 | Imports | The root is read with 18 and an imported member with 17 | every member is read with the root's reading |
| 2 | Contracts of callees | A caller under 17 assumes `ensures low(res)` of a callee as `true`, and a caller under 18 assumes it as unknown | pres and posts are read with the one reading (`SIF:67-68`, `:85-86`) |
| 3 | A callee proved under 18 and called from a function under 17 | the proof of the callee would be used to refute its caller | a load is under one reading; the callee is proved only if the whole load is under 18 |
| 4 | `#[MAJOR]` | a major-only member has one run, so `low` in it has no product reading | upstream keeps one copy (`SIF:52-61`, `:76-78`); native has no `#[MAJOR]`: `major-predicate-simple01.gobra` is undecided until it does, or its three annotations are read as ordinary members, which is what the file expects since it verifies with and without them |

## 5. What the native verifier must do

The native verifier has one refusal today, `hyperRefusal` (`internal/nativegobra/front/raw_fe_hyper.go:99-115`): a package that asks
for a mode other than `off` is undecided, and so is one with a `low`, `lowContext` or `rel` in it. The two readings replace it for
the files of groups B and C, and keep it for everything else.

| Order | Step | Where |
|---|---|---|
| 1 | Keep typing as it is: a `rel` outside `extended` with the flag is a type error, and that is a verdict (group A) | `raw_fe_hyper.go:24-32` |
| 2 | Choose the reading, once, from the root package, by the rule below: **17 for a file that `REQ` 17 names (group B), 18 for a file of group C that has no branch, none otherwise.** The mode alone does not choose it: `declassify-simple1` is mode `on` and is under 17, and `000850` is mode `on` and is under 18. Both are `on`, so a rule by mode would put `000850` under 17, where it would be refused instead of proved. The reading is keyed on the **path of the file**, as `FIRST_RUN.txt` names it, until a property of the file tells the two apart | `raw_hyper_options.go`, `package.go:445-467` |
| 3 | Under 17: replace every `low` and `lowContext` by `true` and every `rel(e, 0)` by `e`; **refuse to prove**: a proof obligation that holds is reported as undecided, and a failure is the ordinary error | new, after typing |
| 4 | Under 18: refuse the package if any function has `if`, `switch` or a loop, if any member is `#[MAJOR]`, or if a `rel` or a `lowContext` occurs; otherwise give each `low(t)` the Boolean of the term `t`, shared by term, **in a predicate body as in any other place** (3.5): a predicate with `low` in its body is defined by that body and is never assumed `true` | new, after typing |
| 5 | In both: a file that asks for the other reading's mode is undecided | `hyperRefusal` |
| 6 | Group D and the two files with a mode but neither `low` nor `rel` (`000878`, `000881`) stay as `REQ` says | `REQ`, "Not among the 17" |

Step 3 has one consequence that the integrator asked about, so it is stated apart: under 17, a function that **verifies** is not
proved. `REQ` 17 says "it may refute and never prove". So `verifyPackage` must mark every package under 17 as undecided when no error
is found, and as refuted with the ordinary id and line when one is. A failure under 17 at an unexpected line or with an unexpected id
is a disagreement, exactly as for an ordinary file.

Step 4 refuses `lowContext` under 18 because `lowContext` is `true` in the product (`SIF:248`), so a proof under 18 with
`lowContext` read as an unknown would prove less than the product, which is sound; but a file with `lowContext` in a proof obligation
needs it `true` to verify, and that is 17's reading. No file of groups B or C has one, so the refusal costs nothing here.

## 6. Per file, what each reading gives

Reading 18 proves **two files today**, `000850.gobra` and `000883.gobra`, and each for a reason of its own: the first by the second
rule (3.4), the second because no unknown is ever read as `true` (3.5). Of the three files of group C,
`major-predicate-simple01` waits for `#[MAJOR]`. Everything else in the table is refuted by 17 (two files) or undecided.

| File | Mode | Expected | Reading | Result |
|---|---|---|---|---|
| `issues/000991-2.gobra` | extended, flag | `assert_error` at 11 | 17 | refutes: the branch is taken, `assert false` fails at 11 |
| `features/hyper_properties/declassify-simple1.gobra` | on | `precondition_error` at 109, 122 | 17, as `REQ` 17 asks | refutes twice; needs r17 and r30 of `KEYS.md` |
| `features/hyper_properties/major-predicate-simple01.gobra` | on | verified | none yet | undecided: `#[MAJOR]` has no native reading |
| `issues/000850.gobra` | on | verified | 18, second rule | proves: `low(x)` and `low(res)` share the unknown |
| `features/hyper_properties/adts-simple01.gobra` | on | verified | undecided | it proves `ensures low(res)` (`:17`): it proves `low`, group D |
| `features/hyper_properties/domains-simple01.gobra` | on | verified | undecided | it proves `ensures low(res)` (`:22`): group D |
| `features/hyper_properties/termination-simple01.gobra` | on | verified | undecided | it proves `ensures low(res)` (`:14`) and branches on `n == 0` (`:16`): group D, and undecided under 18 by its branch rule (3.2) |
| `features/hyper_properties/termination-extended-simple01.gobra` | extended | verified | undecided | it proves an order between runs: group D |
| `features/hyper_properties/rel-simple01.gobra` | extended, flag | verified | undecided | it proves with `rel`: group D |
| `issues/000883.gobra` | on | verified | 18 | proves: assumed in `test2` (`:23-25`), and an unknown in the bodies of `IsLow` and `Pred21` (`:9-11`, `:32-34`), which hold for every unknown; it is the control of 18 against a false proof |
| `features/hyper_properties/simple1.gobra` | on | verified | undecided | it proves `low` (`:110`, `:253`): group D |
| `issues/000831.gobra` | on | verified | undecided | group D |
| `issues/000991-1.gobra` | extended, flag | `assert_error` at 11 | undecided | `rel(t, 0) < rel(t, 1)` compares the runs: group D |

The last seven rows are the eight files of group D, as `REQ` 19 leaves them: undecided.

## 7. Why 17 and 18 must not be mixed

`REQ` says it in one line; here is the reason with the lines. `low` as `true` proves `ensures low(res)` of any function, because
`true` needs nothing. `low` as an unknown refutes every file that verifies, because the verifier chooses it `false`. A load under both
would take the proof from one and the refutation from the other, and both would be wrong for the other's files: the proof is not a
proof of the product (2.1), and the refutation is not a counterexample of the product (3.1). One reading per load, from the root
alone, is the only way to keep each of them what it is.
