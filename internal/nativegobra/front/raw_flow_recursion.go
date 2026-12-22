package front

// A function with decreases promises to return, so each call in it has to end.
// docs/parity-lanes/flow/SEMANTICS.md, Recursion, has the rule; flowForms admits
// no measure but none and one int.

// measure is the decreases clause of q, or nil.
func (q *pkgFunc) measure() *jumpClause {
	for i := range q.spec {
		if q.spec[i].kind == "decreases" {
			return &q.spec[i]
		}
	}
	return nil
}

// reaches reports whether q calls to, directly or through others, in any code of
// their bodies, also in code that no path runs.
func (q *pkgFunc) reaches(to *pkgFunc) bool {
	seen := map[*pkgFunc]bool{}
	next := []*pkgFunc{q}
	for len(next) != 0 {
		f := next[0]
		next = next[1:]
		for _, callee := range f.calls {
			if callee == to {
				return true
			}
			if !seen[callee] {
				seen[callee] = true
				next = append(next, callee)
			}
		}
	}
	return false
}

// ends is what has to hold for the call to end. promised is false if the caller
// promises nothing. The parameters of the callee are bound to the arguments.
func (r *pkgRun) ends() (goal sliceBool, promised bool) {
	mine, its := r.caller.measure(), r.callee.measure()
	switch {
	case mine == nil:
		return sliceTrue, false
	case its == nil:
		return sliceFalse, true
	case !r.callee.reaches(r.caller):
		return sliceTrue, true
	case len(mine.parts) == 0 || len(its.parts) == 0:
		// Gobra ends every tuple with one constant. It is not smaller than itself,
		// and it does not compare with an int.
		return sliceFalse, true
	}
	r.run.site = ""
	old := r.run.int(mine.parts[0], r.run.entry)
	now := r.subInt(its.parts[0], r.callee.home)
	return sliceAll(sliceRel("lt", now, old), sliceRel("ge", old, sliceNum(0))), true
}
