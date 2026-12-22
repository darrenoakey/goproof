# Requests of the flow lane

Nothing here has been compiled.

## 1. Integrator: `cmd/goproof-native/package.go`, `verifyPackage`

Reason: an import that names no package is a `parser_error` in Gobra if it has no
qualifier. The loader returns it as `*front.RawParseErrors`. Without this hunk it is
reported as "malformed or unsupported", so undecided.

```diff
 	p, err := front.LoadGobraPackage(sources, front.PackageOptions{Include: rep.Options.Includes})
+	var parsed *front.RawParseErrors
+	if errors.As(err, &parsed) && len(parsed.Diagnostics()) != 0 {
+		for _, d := range parsed.Diagnostics() {
+			rep.Errors = append(rep.Errors, packageError{Kind: "parser_error", File: filepath.Base(d.Position.Filename), Line: d.Position.Line, Column: d.Position.Column, Message: strings.TrimSpace(d.Message)})
+		}
+		rep.Verdict, rep.ExitCode = "refuted", 1
+		return
+	}
 	var typed *front.RawTypeErrors
```

## 2. Integrator: `V/raw_package_control_test.go`, `TestPackageNamesFollowGoBlocks`

Reason: three cases that were outside the fragment are now decided. They have no
assertion, so nothing in them can fail.

| Case | Was | Is |
|---|---|---|
| `name of an if statement` | undecided | proved |
| `two variables in one declaration` | undecided | proved |
| `two variables defined at once` | undecided | proved |

## 3. Integrator: what a proof of a recursive function says

Reason: a function without `decreases` is proved for the calls that return, and no
more. Its report should say so, for example in the `Reason` of `proveCycle`.

## 4. Frontend: `F/raw_fe_load.go`, `program`

Reason: this turns `switch`, several assignments and results, assignment operators and
calls inside expressions into statements that the executor has. It returns a copy of
`fn` and files specifications, types and enclosing functions of new nodes.

```diff
 		names[name] = true
+		fn, err := flowSharedFunction(c, fn)
+		if err != nil {
+			return nil, err
+		}
 		if err := c.clauses(lane, fn); err != nil {
```

After it, a call that is not pure is found in two places only: as the whole of a
statement, or as the one value of an assignment to a new name. If it has several
results and they are used, `r.resolved(call)` is a `flowTargets`: the names to give the
results to, in order. The lowering of calls, which is yours, has to read it.

A function with a call of a closure or of an interface method is refused by
`flowShared.call`, which does not know whether such a call runs. If `abstraction` lowers them,
please tell me what the checker records for one.
