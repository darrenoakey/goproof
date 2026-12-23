# Solver lane: requests

1. **collections.** `collValue` needs `func (v collValue) term(r *jumpRun) *logic.Term`, as
   `INTEGRATION.md` section 2 asks of every value. Its field is also called `term`, and Go
   allows no field and method of one name, so the field has to be renamed. Without it a
   variable of a collection type cannot be quantified over, and a collection as a trigger refuses.
2. **frontend.** `form:forall` and `form:exists` can stay in the core table: this lane adds no
   typing key, so nothing is registered twice.
3. **types.** `Fresh` for sized integers, with the range as a fact, makes `forall i uint16`
   work; nothing else is needed.
4. **integrator.** Decide about preconditions that nothing satisfies. Upstream verifies such
   functions, here they are undecided: `features/quantifiers/forall-simple1.gobra` (test2),
   `forall-simple4`, `trigger-simple1` and `trigger-simple2` among the pinned files.

## Settled

- `match`: the front end sends a node with parts of its own to its handler (`201dc3b`).
- `collValue` has a method `term` (request 1).

## The value of a domain function (frontend)

`raw_fe_call.go`, `pureCall`, right after `c := l.c`:

```go
	if own, ok := n.data.(interface {
		call(r *jumpRun, x *ast.CallExpr, s jumpState) any
	}); ok {
		return own.call(r, x, s) // a function that a lane declared, such as one of a domain
	}
```

A domain function is an entity of kind `func`, ghost and pure, with a declaration that has no body. Its
result may be of a domain, for which `pureCall` refuses, and it must not become a dependency, since no
`Function` proves it. Until this is in, a file with a function like `pair` is refused.

## `--disableNL` (integrator)

Today every path refuses the option, which is safe. To decide `examples/disableNL.gobra`, which upstream expects to
fail:

- `raw_package.go`, `PackageOptions`: `DisableNL bool`.
- `raw_flow_packages.go`, `check`, after `u.check = c`: set `c.data["--disableNL"] = true` if the option is set. The
  loader has to keep the options for that.
- `raw_flow_imports.go`, `InFileIncludes`: accept `--disableNL`, which has no argument, and refuse the file if
  `options.DisableNL` is not set, as it does for `-I` without directories.
- `cmd/goproof-native/package.go`, `readFrom`: accept it, set the option, and add it to `FromFile`.
- With the option, only the shared path may run. The older loaders do not know it.

The lowering is written (`raw_th_arith.go`).

## Domain axioms and the entry check (integrator)

Axioms go to `r.always`, so they join the entry query when an entry condition has a term. No model of an
axiom over all values of a domain can be confirmed, so that entry stays undecided. Upstream trusts axioms.
Proposed: leave `r.valid` out of the entry query and say in the receipt that axioms are trusted.

## A constructor in the place of a type (frontend)

`raw_fe_walk.go`, `typeExpr`: a constructor of an ADT is a package name of kind `constructor`. In
`ghost var x leaf` the core reports "expected type, but got leaf". Upstream has a type for such a name
(`TypeTyping.scala:214`), and no fixture shows what it accepts, so this must be a refusal:

```go
		case n.kind == "constructor":
			c.refuse(x.Pos(), "a constructor as a type")
			return feUnknown
```

before `case n.kind != "type":`.
