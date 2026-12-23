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

Reason: this turns `switch`, `range`, several assignments and results, assignment
operators and calls inside expressions into statements that the executor has. It
replaces the bodies in place, all of them before one is lowered. It does not copy the
`*ast.FuncDecl`: `feLowered.ends` finds a cycle by comparing declarations, and a copy
would make a recursive call look like an ordinary one.

```diff
 	if err := c.uniqueLocals(); err != nil {
 		return nil, err
 	}
+	if err := flowSharedFunctions(c); err != nil {
+		return nil, err
+	}
```

After it, a call that runs is found in two places only: as the whole of a statement, or
as the one value of an assignment to a new name. If it has several results and they are
used, your `feTargets` are recorded for it.

## 5. Frontend: `F/raw_fe_stmt.go`, `loop`

Reason: Gobra's grammar takes any number of variables before `range`, and more than two
are a type error at the range clause (`loops/range-fail1.gobra`, `range-fail5.gobra`).
The parser refuses such a file. Please keep the others in a new
`feFile.more map[*ast.RangeStmt][]ast.Expr` in place of the refusal, and let `feChildren`
visit them; I then report the error in `flowRangeTyping`.

## 6. Heap: variables that a range declares with `@`

`for _, v@ := range x` (`loops/range3.gobra`) is refused: for an empty `x`, `v` is a new
location with any value, and I have no way to make one.

## 7. Integrator: `cmd/goproof-native/package.go`, `readFrom`

Reason: one reader for option comments. The loader reads them again and refuses a file
whose `-I` was not given to it. The rules are those that `readFrom` has now.

```diff
 	for _, s := range sources {
-		(the loop over inFilePackageOptions)
+		dirs, err := front.InFileIncludes(s.Name, s.Src)
+		if err != nil {
+			return err
+		}
+		for _, path := range dirs {
+			if !filepath.IsAbs(path) {
+				path = filepath.Join(dir, path)
+			}
+			o.Includes = append(o.Includes, path)
+			o.FromFile = append(o.FromFile, "-I")
+		}
 	}
```

## 8. All lanes: names in lowering

After its package was checked, `c.lookup` stops the run if there are imports. A direct
`c.pkg[..]` cannot be stopped: please use `c.uses[id]` in lowering. As far as I read them,
`raw_abs_typing.go`, `raw_abs_interface.go` and `raw_th_adt.go` ask by text; I did not
check whether each does so before the check ends.

## 9. Frontend, heap, types: assignments to memory

`feLowered.convertStatement` converts or stops for a variable. For a place in memory
(`assign:mem:name`, `assign:sel`, `assign:index`) nothing compares the type of the value
with that of the place, so an `int` may go as it is into a `perm`, or a pointer into an
interface. My rewriting now refuses that for the values that it lifts. An ordinary
`x.f = y` does not come through it and needs the same check in `feLowered.statement`,
before the handler of the assignment runs.

## 10. Lanes that own maps, dictionaries, channels and interfaces: `feLowering.Several`, `Through`

The rewriting lets `v, ok := e` through for `m[k]`, `<-c` and `x.(T)`, and calls of an
interface's method once there is a `Through`. In this tree nobody registers either, so
all of it stays undecided. The keys that `severalStatement` asks for are `index:gomap`,
`index:dict`, `un:<-:chan` and `assert type`. `raw_abs_call.go` has `absThrough`, which is not
registered.

## 11. Integrator: `docs/parity-packages/contract.py`

It expects the status `proved` of every function in a report with exit 0. An imported
function that nothing calls now has `contract-only`, if the shared path decides the
package. The pinned cases are of `int` and `bool`, which the package lane decides, and it
checks every function whole; I did not run the script.
