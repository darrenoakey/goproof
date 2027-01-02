// Source-specific dormant dependency-position producer for Gobra
// baa53cceb32035d0edf36bad9f132a92a16d8d06 ProgramTyping.scala,
// Scala 2.13.18 SeqOps.sorted/sortBy and Ordering.on,
// OpenJDK 21 GA (jdk-21+35) Arrays.sort and TimSort.
// Algorithm semantics independently expressed in Go, preserving each
// comparison order of the default (non-legacy) Java comparator path.
// Reviewed run-stack, gallop and forward/backward merge state.
// No public activation or Java runtime.
package implementation

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/viper/deps/timsort"
)

type scopedGlobalPositionOrderUnavailable struct {}
func (*scopedGlobalPositionOrderUnavailable) Error() string {
    return "unresolved pinned global position sort or program product"
}

// ProgramTyping.scala:88 requires tree.root.programs.contains(p).
// PProgram is a case class over its five original constructor fields.
// Use the exact source comparator, not eager builtin receiver-package
// product construction: the latter admitted only a subset of declaration
// kinds and could reject a different earlier file before reaching the
// actual member. Source equality preserves the field-wise short circuit.
func scopedGlobalProgramEqual(stored,incoming *ast.PProgram) bool {
    if stored==nil||incoming==nil { panic(&scopedGlobalPositionOrderUnavailable{}) }
    equal,known:=ast.ScopedAstExactProductEqual(stored,incoming)
    if !known { panic(&scopedGlobalPositionOrderUnavailable{}) }
    return equal
}

// Source SeqOps.sorted bypasses comparison for empty or singleton
// vectors; the comparator obtains the original position key from each
// argument strictly in the source order. No second key after a failure.
func scopedSortGlobalDeclsByPosition(decls []*ast.PVarDecl,key func(*ast.PVarDecl)(int,int)) {
    if len(decls)<2 { return }
    if !timsort.SourceLength(len(decls))||key==nil { panic(&scopedGlobalPositionOrderUnavailable{}) }
    compare:=func(a,b *ast.PVarDecl) int {
        al,ac:=key(a)
        if int64(al)< -(1<<31)||int64(al)>(1<<31)-1||int64(ac)< -(1<<31)||int64(ac)>(1<<31)-1 { panic(&scopedGlobalPositionOrderUnavailable{}) }
        bl,bc:=key(b)
        if int64(bl)< -(1<<31)||int64(bl)>(1<<31)-1||int64(bc)< -(1<<31)||int64(bc)>(1<<31)-1 { panic(&scopedGlobalPositionOrderUnavailable{}) }
        if al<bl { return -1 }
        if al>bl { return 1 }
        if ac<bc { return -1 }
        if ac>bc { return 1 }
        return 0
    }
    timsort.Sort(decls,compare)
}

