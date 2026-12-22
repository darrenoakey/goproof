# Files upstream accepts and Go rejects

Two unmodified Gobra v26.09 files, both without an annotation, so upstream's
convention expects them to verify. Native reports a type error in each. They
stay counted as disagreements.

**Cause.** All four reported lines use `:=` on a parameter or a named result:
`t := 4` in `000004`, and `x := 1`, `y := 2`, `x := 1` in `000019`. Parameters
and results share the block of the function body, so nothing new is declared,
and Go rejects the file with "no new variables on left side of :=".

**Why Gobra accepts it.** Established by reading its source at the pinned
commit, not by running it. `StmtTyping.scala`, case `PShortVarDecl`, says
`TODO: check that at least one of the variables is new` and makes no such check.
`NameResolution.scala` declares the name only when it is not already defined in
the scope (`PIdnUnk`, `defenvout`), and gives a function body no scope of its
own (`scopeSpecialCaseWithNoNewScope`). The statement becomes an assignment.

**Decision.** Native keeps the type error. A file that the Go compiler rejects
has no executable to prove anything about, and the single-file lane already
rejects the same statement. Matching upstream here would mean copying a missing
check. If exact agreement is wanted later, the change is one branch in
`pkgCheck.body`: treat `:=` on a name of the same block as `=`. By reading, that
could settle `000004` only: `000019` also has functions with unnamed or several
results in calls, which are outside the package fragment, so it would become
undecided.

`TestDocumentedDivergences` pins both files and exactly these four sites.
