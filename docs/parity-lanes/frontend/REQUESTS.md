# Requests of the frontend lane

Written against `60ab695`. None of it has been compiled. No hunk changes what a
present loader does: `lower` is nil for all of them.

## 1. Integrator: hooks in `F/raw_jump_exec.go`

Reason: a lane's construct must be reached from inside `if`, `for` and blocks,
which only the executor's own recursion can do. Every hook asks one interface,
which this lane implements in `raw_fe_lower.go` over the registries of
`LOWERING.md`.

```go
// jumpLowering gives the meaning of what the executor does not know. Each method
// reports whether the construct is its own. A construct that is its own and that
// it cannot model stops the run with r.stop.
type jumpLowering interface {
	statement(r *jumpRun, st ast.Stmt, s jumpState, loops []jumpTarget, next func(jumpState)) bool
	value(r *jumpRun, e ast.Expr, s jumpState) (any, bool)
	inhale(r *jumpRun, e ast.Expr, s jumpState) (jumpState, bool)
	exhale(r *jumpRun, e ast.Expr, s jumpState, reason string, at token.Position) (out jumpState, ok, own bool)
	fresh(r *jumpRun, name string, typ ast.Expr, s jumpState) (jumpState, bool)
	zero(r *jumpRun, typ ast.Expr) (any, bool)
}
```

In `jumpRun`:

```diff
 	pkg  pkgNames
 	deps map[string]bool // callees met, package lane only
+	// lower is set for files read by the shared parser only.
+	lower jumpLowering
 }
```

At the top of `statement`:

```diff
 func (r *jumpRun) statement(st ast.Stmt, label string, s jumpState, loops []jumpTarget, next func(jumpState)) {
+	if r.lower != nil && r.lower.statement(r, st, s, loops, next) {
+		return
+	}
 	switch x := st.(type) {
```

At the top of `value`, `int` and `bool`:

```diff
 func (r *jumpRun) value(e ast.Expr, s jumpState) any {
+	if r.lower != nil {
+		if v, own := r.lower.value(r, e, s); own {
+			return v
+		}
+	}
```
```diff
 func (r *jumpRun) int(e ast.Expr, s jumpState) sliceInt {
+	if r.lower != nil {
+		if v, own := r.lower.value(r, e, s); own {
+			if n, ok := v.(sliceInt); ok {
+				return n
+			}
+			r.stop(r.fail(e.Pos(), "an integer was expected"))
+			return sliceNum(0)
+		}
+	}
```
```diff
 func (r *jumpRun) bool(e ast.Expr, s jumpState) sliceBool {
+	if r.lower != nil {
+		if v, own := r.lower.value(r, e, s); own {
+			if b, ok := v.(sliceBool); ok {
+				return b
+			}
+			r.stop(r.fail(e.Pos(), "a condition was expected"))
+			return sliceFalse
+		}
+	}
```

Two methods in place of `s.knowing(r.clause(q, s))` for `requires` and for the
invariants that are assumed at a loop head, and of `r.check(s, r.clause(q, s),
reason, q.pos)` for `ensures`, `assert` and `keep`:

```go
// assume adds an assertion to the state.
func (r *jumpRun) assume(q jumpClause, s jumpState) jumpState {
	if r.lower != nil && len(q.parts) == 1 {
		if out, own := r.lower.inhale(r, q.parts[0], s); own {
			return out
		}
	}
	return s.knowing(r.clause(q, s))
}

// demand records an assertion as an obligation and takes it out of the state.
func (r *jumpRun) demand(q jumpClause, s jumpState, reason string) (jumpState, bool) {
	if r.lower != nil && len(q.parts) == 1 {
		if out, ok, own := r.lower.exhale(r, q.parts[0], s, reason, q.pos); own {
			return out, ok
		}
	}
	return r.check(s, r.clause(q, s), reason, q.pos)
}
```

`lowerFunction` and the `*ast.DeclStmt` case know `int` and `bool` only. Where
they give a parameter an unknown value, or a result or a variable its zero value,
please ask `r.lower.fresh` and `r.lower.zero` first, with the type expression of
the declaration. `jumpFields` refuses other types; with `lower` set, please let it
accept any type and record the kind as `""`, since the checker has typed the file.

Two traps:

- The value hook runs before `int` and `bool` look a name up, so this lane never
  claims an `*ast.Ident`, a parenthesis or an operator over integers.
- `loopWrites` has to refuse a statement that it does not know, as
  `INTEGRATION.md` 3 says. This lane does not assume that it does.

## 2. Integrator: `LoadGobraPackage` in `F/raw_package.go`

Reason: `goproof-native package` is the command that the survey runs, and it never
reaches `LoadGobraSnapshot`. The first of these errors is a refusal; the shared
path then decides the file alone. A type error from the package lane stays final.

```diff
 	main := &pkgPackage{loading: true}
 	if err := L.read(main, sources); err != nil {
-		return nil, err
+		return loadSharedPackage(sources, options, err)
 	}
 	if err := L.link(main); err != nil {
-		return nil, err
+		return loadSharedPackage(sources, options, err)
 	}
 	main.loading = false
 	if len(main.issues) != 0 {
 		return nil, &RawTypeErrors{issues: slices.Clone(main.issues)}
 	}
-	return L.lower(main)
+	p, err := L.lower(main)
+	if err != nil {
+		return loadSharedPackage(sources, options, err)
+	}
+	return p, nil
```

`loadSharedPackage(sources []PackageSource, options PackageOptions, refused error)
(*Program, error)` is this lane's, in `raw_fe_load.go`. It returns `refused` for
more than one file, for any import and for anything it does not model.

## 3. Integrator: assignments in `loopWrites`

`jumpWrites.statement` takes an assignment to anything but a name for a statement
whose writes are not known, so a loop with `p.f = 1` or `a[i]++` is refused.
`feLowered.writes` now answers for these: the variable for a part of a struct or
an array, nothing for what is behind a pointer or in a slice or map. In `set`:

```diff
 			if id, ok := e.(*ast.Ident); ok {
 				w.names[id.Name] = true
+			} else if w.lowering != nil {
+				w.asks(st, st)
 			} else {
```

An assignment to a part has the lowering keys `assign:index:slice`,
`assign:sel:pointer`, `assign:un:*:pointer` and so on, in `feLowering.Stmts`.

## 4. Integrator: a point whose failure decides nothing

Done in another form: `r.incomplete` (`994a223`).

## 5. Abstraction: `absHidden` and names looked up last (E1, T72)

`absHidden` asks `c.lookup`, which also finds constructors, domain functions and members of an
import with a dot. `tryLookupAt` looks in the first table only (`NameResolution.scala:457`),
so upstream reports no hidden name there, and native reports one. What the name then means in
the proof was not read, so refuse. `c.declared` is that first table. In `raw_abs_closure.go`:

```diff
-		if c.lookup(id.Name) != nil || len(c.qualifier(id)) != 0 {
+		if c.declared(id.Name) != nil || len(c.qualifier(id)) != 0 {
 			out = id
-		} else if feForeign[id.Name] {
+		} else if feForeign[id.Name] || c.lookup(id.Name) != nil {
 			known = false
 		}
```
