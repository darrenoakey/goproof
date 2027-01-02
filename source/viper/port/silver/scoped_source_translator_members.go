// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala94/104/137/145/151/179–196 actual mutable HashMap
// String -> Node, source apply/get/put/update distinct operations.
package silver
import(
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/scalavalue"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/rt"
)
type sourceTranslatorMembersOwner struct{
    self *Translator
    program *PProgram
    native *rt.MutMap[string,Node]
    table *scalachamp.SourceMutableLookupMap[string,Node]
}
func sourceInitTranslatorMembers(x *Translator)bool{
    if x==nil||x.self!=x||x.members==nil||!x.members.IsEmpty()||x.sourceMembers!=nil{return false}
    if _,known:=sourcePProgramFields(x.program);!known{return false}
    keys,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,func(a,b string)(bool,bool){
        return a==b,utf8.ValidString(a)&&utf8.ValidString(b)
    },func(a,b string)(bool,bool){return false,false})
    if !k{return false}
    table,k:=scalachamp.NewSourceMutableLookupMap[string,Node](keys);if !k{return false}
    x.sourceMembers=&sourceTranslatorMembersOwner{x,x.program,x.members,table}
    return true
}
func sourceTranslatorMembersKnown(x *Translator)bool{
    if x==nil||x.sourceMembers==nil||x.self!=x{return false}
    o:=x.sourceMembers
    if o.program!=x.program{return false}
    if _,known:=sourcePProgramFields(x.program);!known{return false}
    return o.self==x&&o.table!=nil&&o.native==x.members&&o.native!=nil&&o.native.IsEmpty()
}
func(x *Translator)memberApply(name string)Node{
    if x.sourceMembers==nil{if sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator subclass member map"})};return x.members.Apply(name)}
    if !sourceTranslatorMembersKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members.apply owner"})}
    // Original HashMap.apply directly findNode, no Option allocation.
    value,found,k:=x.sourceMembers.table.Get(name)
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members.apply"})}
    if !found{panic(rt.NewNoSuchElementException("key not found: "+name))}
    return value
}
func(x *Translator)sourceMemberGet(name string)(sourceoption.Option[Node],bool){
    no:=sourceoption.None[Node]()
    if !sourceTranslatorMembersKnown(x){return no,false}
    value,found,k:=x.sourceMembers.table.Get(name);if !k{return no,false}
    if !found{return no,true}
    return sourceoption.Some(value),true
}
func(x *Translator)memberLookup(name string)(Node,bool){
    if x.sourceMembers==nil{if sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator subclass member map"})};return x.members.Lookup(name)}
    // Original members.get creates actual fresh Some or canonical
    // None before the existing native selected type-match projection.
    value,k:=x.sourceMemberGet(name);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members.get"})}
    if value.IsEmpty(){return nil,false}
    return value.Get(),true
}
func(x *Translator)memberPut(name string,value Node){
    if x.sourceMembers==nil{if sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator subclass member map"})};x.members.Put(name,value);return}
    if !sourceTranslatorMembersKnown(x)||!sourcePureFunctionNodeOwned(value){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members.put owner"})}
    // Original signature registration uses put returning Option,
    // even when original Unit method discards its result.
    _,k:=x.sourceMembers.table.Put(name,value);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members.put"})}
}
func(x *Translator)memberUpdate(name string,value Node){
    if x.sourceMembers==nil{if sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator subclass member map"})};x.members.Put(name,value);return}
    if !sourceTranslatorMembersKnown(x)||!sourcePureFunctionNodeOwned(value)||!x.sourceMembers.table.AddOne(name,value){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members.update"})}
}
