// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original PProgram imported/members first-list and pos/localErrors/
// offsets/rawProgram second-list changed source Rewritable constructor.
package silver
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewriterlist")
func sourceTerminationProgramProductEqual(a,b *PProgram,active map[[2]*PProgram]bool)(bool,bool){
 x,xk:=sourcePProgramFields(a);y,yk:=sourcePProgramFields(b)
 if !xk||!yk||active==nil{return false,false}
 if a==b{return true,true}
 pair:=[2]*PProgram{a,b};if active[pair]{return false,false}
 active[pair]=true;defer delete(active,pair)
 same,known:=sourcewriterlist.Equal(x.imported,y.imported,func(a,b *PProgram)(bool,bool){return sourceTerminationProgramProductEqual(a,b,active)})
 if !known||!same{return same,known}
 return sourcewriterlist.Equal(x.members,y.members,func(a,b PMember)(bool,bool){return sourceTerminationRootProductEqual(a,b,active)})
}
func sourceTerminationRootProductEqual(a,b PNode,active map[[2]*PProgram]bool)(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b){return false,false}
 if a==b{return true,true}
 switch x:=a.(type){
 case *PProgram:y,ok:=b.(*PProgram);if !ok{return false,false};return sourceTerminationProgramProductEqual(x,y,active)
 case PMember:y,ok:=b.(PMember);if !ok{return false,false};return sourceTerminationCallableProductEqual(x,y)
 }
 return false,false
}
func sourceTerminationChangedPProgramConstructor(p *PProgram,mapped sourcewriterlist.List[any])(*PProgram,bool){
 o,known:=sourcePProgramFields(p);if !known||!mapped.Known()||mapped.Len()!=2{return nil,false}
 _=RewritableObj.primaryConstructors(p)
 // Original initial Seq.empty, then HasExtraValList original distinct
 // Seq(pos, localErrors, offsets, rawProgram) and position-None map.
 second:=sourcewriterlist.Nil[any]()
 posOverride:=sourceoption.None[Pos]()
 raw:=p.GetExtraVals();if len(raw)!=4{return nil,false}
 pos,pok:=raw[0].(Pos);errors,eok:=raw[1].([]ParseReport);offsets,ook:=raw[2].([]int);program,rok:=raw[3].(string)
 if !pok||!eok||!ook||!rok||!sourceProgramListMatches(o.localErrors,errors)||!sourceProgramOffsetsMatch(o.sourceOffsets,offsets)||program!=p.rawProgram{return nil,false}
 second=sourcewriterlist.Literal[any](pos,o.localErrors,o.sourceOffsets,program)
 second=sourcewriterlist.Map(second,func(v any)any{if posOverride.IsDefined(){return posOverride.Get()};return v})
 args:=sourcewriterlist.Concat(mapped,second).Values()
 if len(args)!=6{return nil,false}
 imported,iok:=args[0].(sourcewriterlist.List[*PProgram]);members,mok:=args[1].(sourcewriterlist.List[PMember]);newPos,npok:=args[2].(Pos);localErrors,leok:=args[3].(sourcewriterlist.List[ParseReport]);off,ofok:=args[4].(*sourceProgramOffsets);rawProgram,rpok:=args[5].(string)
 if !iok||!mok||!npok||!leok||!ofok||!rpok||off==nil||!sourceProgramOffsetsMatch(off,off.native){return nil,false}
 return newSourcePProgram(imported,members,newPos,localErrors,off.native,rawProgram,off),true
}
