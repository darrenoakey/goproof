// Source: pinned Gobra Parser.scala:359-365, errors.groupBy(_.position.get.file).
// This helper is dormant until every source Path provider and native byte
// representation is supported. It does not report errors or activate a fallback.
package frontend

import (
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/reporting"
    "gobra-direct/viper/rt"
)

// sourceParserErrorGroups prepares the original immutable HashMap iterator
// order for the admitted canonical default Unix and ZIP ASCII Path domain. The
// actual source grouping folds the strict Vector in order and retains one
// key per source equality group. Each group preserves original error order.
func sourceParserErrorGroups(errors []*reporting.ParserError) ([]scalachamp.MapEntry[*rt.Path,[]*reporting.ParserError],bool) {
    keys,ok:=scalachamp.NewOps(rt.SourceCanonicalPathHash,rt.SourceCanonicalPathEqual,
        func(*rt.Path,*rt.Path)(bool,bool){return false,false})
    if !ok{return nil,false}
    // Mutable grouping emits unique keys. If some other operation attempted
    // to observe a Vector's erased reference identity, it would be unknown;
    // a native slice must not be used as a substitute.
    ops,ok:=scalachamp.NewMapOps(keys,func([]*reporting.ParserError,[]*reporting.ParserError)(bool,bool){return false,false})
    if !ok{return nil,false}
    grouped,ok:=scalachamp.GroupByVector(errors,ops,func(err *reporting.ParserError)(*rt.Path,bool){
        // This is exactly the source .position.get.file projection, including
        // its actual missing-Option failure. Unknown provider hashes stop the
        // preparation without publishing any partially grouped result.
        return parserErrorFile(err),true
    })
    if !ok{return nil,false}
    return grouped.Entries()
}
