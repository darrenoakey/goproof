// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala427–443 actual changed PDomainType source copy;
// ParseAstKeyword31/68 grouped and delimited update.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceParserDomainWithArgs(t *PDomainType,replacement sourcewriterlist.List[PType])(*PDomainType,bool){
    o,k:=sourceParsedDomainProduct(t);if !k||!replacement.Known(){return nil,false}
    // Actual s.length before args.isEmpty; same object only in this guard.
    if replacement.Len()==0&&o.args.IsEmpty(){return t,true}
    if o.args.IsEmpty(){return nil,false}
    group:=o.args.Get()
    // PGrouped.update(s) constructs L, independently updates inner,
    // then R and position; original Some around new group before copy.
    l:=group.L()
    updated,k:=sourcePDelimitedUpdate(group.Inner(),replacement);if !k{return nil,false}
    next:=NewPGrouped(l,updated,group.R(),group.Pos())
    actual:=sourceoption.Some(next)
    // Original named args value before default domain getter and position.
    return newSourceParsedDomainType(t.Domain(),actual,t.Pos()),true
}
