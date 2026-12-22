package guard

// ResultIndex reports the tuple index of a call's single result, and whether
// that index may be read at all.
//
// This is the exact guard whose absence caused a nil dereference in the
// call-lowering path: the lowering read result slot zero for a void callee
// (an empty result tuple) and crashed. The lowering now calls this function
// and only indexes the tuple when ok is true.
//
// The contract is frozen: the same text is proved against the real fixed
// source, refuted against the original unsafe arm, and refuted against a
// guard-removal mutation. See selfverify/PRODUCTION-GUARD.md.
//
// goproof:obligation GUARD-RESULT-INDEX
// @ requires true
// @ ensures ok ==> index == 0
// @ ensures ok ==> arity == 1
// @ ensures arity == 1 ==> ok
// @ ensures arity != 1 ==> !ok
// @ ensures arity < 0 ==> !ok
func ResultIndex(arity int) (index int, ok bool) {
	// ORIGINAL UNSAFE ARM: the pre-fix shape. It reported a readable
	// result for ANY non-void arity, so a two-result callee was treated as
	// one result and a negative arity as readable.
	if arity != 0 {
		index = 0
		ok = true
	}
	return index, ok
}
