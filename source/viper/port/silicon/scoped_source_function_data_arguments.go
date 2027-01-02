// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionDataArguments struct{
 self *sourceFunctionDataArguments;prefix *sourceFunctionDataPrefix
 arguments,argumentsDuringVerification sourcewriterlist.List[*Var]
 argumentExpsDuringVerification,argumentExps sourcewriterlist.List[sourceoption.Option[silver.AbstractLocalVar]]
}
func sourceFunctionDataAppendValues(left sourcewriterlist.List[*Var],mapping scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var])(sourcewriterlist.List[*Var],bool){
 // Original values Iterable result before invocation of List ++; actual
 // fresh strict builder completes left before independent right iterator.
 view,k:=mapping.ValuesView();if !k{return sourcewriterlist.List[*Var]{},false}
 return sourcewriterlist.AppendIterableQualified(left,func()(func()(bool,bool),func()(*Var,bool),bool){
  i,k:=view.Iterator();if !k{return nil,nil,false};return i.HasNext,i.Next,true
 })
}
func sourceFunctionDataDebugFalse(w *sourceFunctionDataPrefixEffects)bool{
 c,k:=w.config();if !k||c==nil{return false};option,k:=w.enableDebugging(c);if !k||option==nil{return false};debug,k:=option.ToOption();return k&&debug.IsDefined()&&!debug.Get()
}
func sourceFunctionDataBuildArguments(o *sourceFunctionDataPrefix)(*sourceFunctionDataArguments,bool){
 if !sourceFunctionDataPrefixKnown(o)||o.arguments!=nil{return nil,false};w:=o.effects
 a:=&sourceFunctionDataArguments{prefix:o};a.self=a
 // Original independent arguments and argumentsDuringFunctionVerification.
 var k bool;a.arguments,k=sourceFunctionDataAppendValues(o.stateArgs,o.formalArgs);if !k{return nil,false}
 module,k:=sourcePredefModule(w.encoding.sourceDefaultEncoding.predef);if !k{return nil,false}
 start:=sourcewriterlist.Literal(module.Qs());a.argumentsDuringVerification,k=sourceFunctionDataAppendValues(start,o.formalArgs);if !k{return nil,false}
 // Independent current debug guard before each original Seq.fill.
 if !sourceFunctionDataDebugFalse(w){return nil,false};size,k:=o.formalArgs.Size();if !k||int(int32(size))!=size{return nil,false}
 none:=func()(sourceoption.Option[silver.AbstractLocalVar],bool){return sourceoption.None[silver.AbstractLocalVar](),true}
 a.argumentExpsDuringVerification,k=sourcewriterlist.FillQualified(1+int32(size),none);if !k{return nil,false}
 if !sourceFunctionDataDebugFalse(w){return nil,false};stateSize:=o.stateArgs.Len();size,k=o.formalArgs.Size();if !k||int(int32(size))!=size||int(int32(stateSize))!=stateSize{return nil,false}
 a.argumentExps,k=sourcewriterlist.FillQualified(int32(stateSize)+int32(size),none);if !k{return nil,false}
 o.arguments=a;return a,true
}
