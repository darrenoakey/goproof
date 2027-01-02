// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SilFrontend.scala266–283 selected explicit members branch.
package silver
import("strings";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
type sourceFrontendSelectionArray struct{values []string}
type sourceFrontendSelectionArraySeq struct{array *sourceFrontendSelectionArray}
type sourceFrontendSelectionArrayIterator struct{array *sourceFrontendSelectionArray;pos,len int}
func sourceFrontendSelectionSplit(names string)(*sourceFrontendSelectionArray,bool){
 // Exact selected Java fixed ASCII comma fastpath, limit zero.
 for i:=0;i<len(names);i++{if names[i]>127{return nil,false}}
 list:=make([]string,0);off:=0
 for{next:=strings.IndexByte(names[off:],',');if next<0{break};next+=off;list=append(list,names[off:next]);off=next+1}
 if off==0{return &sourceFrontendSelectionArray{[]string{names}},true}
 list=append(list,names[off:]);n:=len(list);for n>0&&list[n-1]==""{n--}
 out:=make([]string,n);copy(out,list[:n]);return &sourceFrontendSelectionArray{out},true
}
func sourceFrontendSelectionSet(names string)(scalachamp.Set[string],bool){
 var no scalachamp.Set[string];array,k:=sourceFrontendSelectionSplit(names);if !k{return no,false}
 // Original Predef.wrapRefArray mutable.ArraySeq.ofRef; empty
 // canonical mutable wrapper logical zero, no iterator demanded.
 wrapped:=&sourceFrontendSelectionArraySeq{array}
 keys,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !k{return no,false}
 if len(wrapped.array.values)==0{return scalachamp.Empty(keys,scalachamp.SetFactory)}
 builder,k:=scalachamp.NewBuilder(keys,scalachamp.SetFactory);if !k{return no,false}
 it:=&sourceFrontendSelectionArrayIterator{wrapped.array,0,len(wrapped.array.values)}
 for it.pos<it.len{v:=it.array.values[it.pos];it.pos++;if !builder.Add(v){return no,false}}
 return builder.Result(),true
}
func sourceBindFrontendChopperEffects(b *SilFrontendBase,effects *sourceChopperMetricEffects)bool{
 if b==nil||!effects.known(){return false};o,k:=b.sourceStateFields();if !k||o.chopperEffects!=nil{return false};o.chopperEffects=effects;return true
}
func(b *SilFrontendBase)sourceFrontendChopperSelect(input *Program,names string)(*Program,bool){
 namesSet,k:=sourceFrontendSelectionSet(names);if !k{return nil,false}
 selector:=sourceoption.Some[sourceChopperMemberSelector](func(m Member)(bool,bool){return namesSet.Contains(m.Name())})
 bound:=sourceoption.Some(1)
 o,k:=b.sourceStateFields();if !k{return nil,false}
 chopped,k:=sourceChopperChop(input,selector,bound,Default,true,o.chopperEffects);if !k{return nil,false}
 if chopped.Len()!=0{return chopped.At(0),true}
 // Original independent reporter receiver then warning construction,
 // singleton warning List, report, then fresh six-empty Program.
 reporter:=b.Self().(SilFrontend).Reporter()
 warning,k:=sourceNewDiagnosticReport(4,"No members were selected.",input.Pos());if !k{return nil,false}
 w,k:=warning.(*TypecheckerWarning);if !k{return nil,false}
 message,k:=newSourceFrontendTypeWarnings(sourcewriterlist.Literal(w));if !k{return nil,false};reporter.Report(message)
 fields:=ScopedSourceProgramFields{Domains:sourcewriterlist.Nil[*Domain](),Fields:sourcewriterlist.Nil[*Field](),Functions:sourcewriterlist.Nil[*Function](),Predicates:sourcewriterlist.Nil[*Predicate](),Methods:sourcewriterlist.Nil[*Method](),Extensions:sourcewriterlist.Nil[ExtensionMember]()}
 return NewScopedSourceProgram(fields,input.Pos(),input.Info(),input.ErrT())
}
