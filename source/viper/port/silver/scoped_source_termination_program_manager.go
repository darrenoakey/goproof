// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original ProgramManager.scala20–45 actual source eager usedNames.
package silver
import("strconv";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
type sourceProgramManagerOwner struct{self ProgramManager;base *ProgramManagerBase;program *Program;usedNames *scalachamp.SourceDistinctSet[string]}
func sourceInitProgramManager(b *ProgramManagerBase,self ProgramManager)bool{
 if b==nil||self==nil||b.sourceManager!=nil||b.usedNames!=nil{return false}
 p:=self.Program();if _,k:=ScopedSourceProgramFieldsOf(p);!k{return false}
 b.InitSelf(self)
 decls,k:=sourceScopeTransitiveDecls(p,make(map[Node]bool));if !k||!decls.list.Known(){return false}
 // Actual complete transitiveScopedDecls.map(_.name) before
 // source mutable.Set(varargs List) factory.
 names,k:=sourcewriterlist.MapQualified(decls.list,func(d Declaration)(string,bool){node,ok:=d.(Node);if !ok||!sourcePureFunctionNodeOwned(node){return "",false};name:=d.Name();_,k:=SourceCauseStringEqual(name,name);return name,k});if !k{return false}
 ops,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,true});if !k{return false}
 size:=-1;if names.IsEmpty(){size=0}
 rest:=names
 used,k:=scalachamp.NewSourceListMutableSet(size,func()(string,bool,bool){if rest.IsEmpty(){return "",false,true};v:=sourcewriterlist.Head(rest);rest=sourcewriterlist.DropOne(rest);return v,true,true},ops)
 if !k{return false}
 b.sourceManager=&sourceProgramManagerOwner{self,b,p,used}
 return true
}
func sourceProgramManagerFields(b *ProgramManagerBase)(*sourceProgramManagerOwner,bool){
 if b==nil||b.sourceManager==nil||b.usedNames!=nil{return nil,false}
 o:=b.sourceManager
 if o.base!=b||b.Self()!=o.self||o.self.Program()!=o.program||o.usedNames==nil{return nil,false}
 _,k:=ScopedSourceProgramFieldsOf(o.program);return o,k
}
func sourceProgramManagerContains(b *ProgramManagerBase,name string)(bool,bool){
 o,k:=sourceProgramManagerFields(b);if !k{return false,false};return o.usedNames.Contains(name)
}
func sourceProgramManagerUniqueName(b *ProgramManagerBase,name string)(string,bool){
 o,k:=sourceProgramManagerFields(b);if !k{return "",false}
 i:=int32(1);newName:=name
 for{
   used,k:=sourceProgramManagerContains(b,newName);if !k{return "",false};if !used{break}
   newName=name+strconv.FormatInt(int64(i),10);i++
 }
 // Original mutable usedNames.add result ignored.
 _,k=o.usedNames.Add(newName);return newName,k
}
