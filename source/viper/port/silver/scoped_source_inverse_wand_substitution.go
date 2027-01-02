// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// InverseFunctions.scala89 actual bodyVars.zip(formalArgs.map localVar).toMap.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
)
type sourceInverseWandPair struct{original Exp;replacement *LocalVar}
func sourceInverseWandSubstitution(p *sourceInverseWandPrefix)(scalachamp.Map[Exp,*LocalVar],bool){
 var no scalachamp.Map[Exp,*LocalVar]
 if p==nil||!p.bodyVars.Known()||!p.args.Known(){return no,false}
 vars:=p.bodyVars
 // Original fresh formalArgs.map before shorter strict Vector.zip.
 locals,known:=sourcewriterlist.MapQualified(p.args,func(v *LocalVarDecl)(*LocalVar,bool){
    if v==nil||v.Self()!=v{return nil,false};return v.LocalVar(),true
 })
 if !known{return no,false}
 size:=vars.Len()
 var values []*sourceInverseWandPair
 index:=0
 for tail:=locals;index<size&&!tail.IsEmpty();tail=sourcewriterlist.DropOne(tail){
    values=append(values,&sourceInverseWandPair{vars.At(index),sourcewriterlist.Head(tail)})
    index++
 }
 pairs,known:=sourcewritervec.BuildFrom(vars,values);if !known{return no,false}
 keys,known:=scalachamp.NewOps(
    func(e Exp)(uint32,bool){return ScopedSourceFunctionChildHash(e)},
    func(a,b Exp)(bool,bool){return sourceParsedNodeEqual(a,b)},
    func(a,b Exp)(bool,bool){if !sourceParsedProductAdmitted(a)||!sourceParsedProductAdmitted(b){return false,false};return a==b,true},
 )
 if !known{return no,false}
 ops,known:=scalachamp.NewMapOps(keys,SourceLocalVarSame);if !known{return no,false}
 builder,known:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !known{return no,false}
 for j:=0;j<pairs.Len();j++{pair:=pairs.At(j);if pair==nil||!builder.Add(pair.original,pair.replacement){return no,false}}
 return builder.Result(),true
}
func sourceInverseWandReplace(p *sourceInverseWandPrefix)(*MagicWand,bool){
 m,known:=sourceInverseWandSubstitution(p);if !known{return nil,false}
 if m.Len()==0{return p.wand,true}
 rule:=sourcePermissionTransformRule{
    defined:func(n Node)(bool,bool){e,ok:=n.(Exp);if !ok{return false,true};return m.Contains(e)},
    apply:func(n Node)(Node,bool){
        e,ok:=n.(Exp);if !ok{return nil,false}
        found,known:=m.Contains(e);if !known||!found{return nil,false}
        value,present,known:=m.Get(e);return value,present&&known
    },
 }
 n,known:=sourcePermissionRootTransform(p.wand,rule,false)
 if !known{return nil,false}
 result,ok:=n.(*MagicWand);return result,ok
}
