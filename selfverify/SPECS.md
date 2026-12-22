# Independently authored contracts for the arity/index slice

These are the contracts the verifier will be asked to prove. They are
written against a small, pure Go module `selfverify/arity` that captures the
result-arity and index predicates, extracted faithfully from the lowering
code's intent. Each contract is one the verifier can decide today.

## Arity guards (pure, total, no solver needed to state)

```go
// ResultArity classifies a call's result count.
// @ ensures n == 0 ==> kind == 0
// @ ensures n == 1 ==> kind == 1
// @ ensures n > 1  ==> kind == 2
// @ ensures n < 0  ==> kind == 2
func ResultArity(n int) (kind int)
```

`ResultArity` must never return "one result" for `n != 1`, and must never
return "void" for `n != 0`. A negative arity is treated as unsupported.

```go
// MayReadResult reports whether result slot zero may be read.
// @ ensures kind == 1 ==> ok
// @ ensures kind != 1 ==> !ok
func MayReadResult(kind int) (ok bool)
```

This is the guard whose absence caused the nil dereference.

```go
// ResultCellCount is the number of cells a result binding must create.
// @ requires kind == 1 || kind == 0
// @ ensures kind == 0 ==> n == 0
// @ ensures kind == 1 && array ==> n == length
// @ ensures kind == 1 && !array ==> n == 1
func ResultCellCount(kind int, array bool, length int) (n int)
```

## Index bounds

```go
// InBounds reports whether a constant index names a real cell.
// @ ensures lo <= k && k < lo+n
func InBounds(k, lo, n int) (ok bool)
```

The verifier must **refute** the wrong version (`k <= lo+n`) and prove the
right one.

```go
// CellFor returns the cell a constant index names, or a flag when the
// index is out of range. It must not fabricate a cell for a bad index.
// @ requires 0 <= k && k < len
// @ ensures ok
// @ ensures !ok ==> k < 0 || k >= len
func CellFor(k, length int) (ok bool)
```

## Void call and define-from-call

```go
// BindDefineFromCall reports whether `x := f()` can bind x.
// @ ensures hasResult ==> bindable
// @ ensures !hasResult ==> !bindable
func BindDefineFromCall(hasResult bool) (bindable bool)
```

A void callee must yield `bindable == false`; the verifier must prove the
`!hasResult` case and refute a mutation that returns `true` for it.

## Mutations the verifier must reject

Each contract above has a deliberately wrong twin in `mutations/`. The
self-verification lane proves the right one and **refutes** the wrong one.
A verifier that proves both is unsound; one that refutes both is useless.
