// Pinned Gobra Program.scala:1318–1323 and Node.scala:140–142.
// Actual Parameter.In first constructor list and typed replacement Map.
// Dormant source prerequisite, no generic Kiama traversal replacement.
package internal

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// Scala nested case-class product prefix is "In", not the native
// ParameterIn spelling. Its second parameter list Info is excluded.
func ScopedSourceParameterInHash(p *ParameterIn)(uint32,bool){
    if p==nil{return 0,false}
    id,ok:=util.ScalaUTF16StringHash(p.Id)
    if !ok{return 0,false}
    typ,ok:=ScopedSourceInternalTypeHash(p.Typ_)
    if !ok{return 0,false}
    return util.ScalaCaseClassValueHash("In",id,typ)
}
func ScopedSourceParameterInEqual(a,b *ParameterIn)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    if !utf8.ValidString(a.Id)||!utf8.ValidString(b.Id){return false,false}
    if a.Id!=b.Id{return false,true}
    return ScopedSourceInternalTypeEqual(a.Typ_,b.Typ_)
}
func ScopedSourceParameterInSame(a,b *ParameterIn)(bool,bool){
    if a==nil||b==nil{return false,false}
    return a==b,true
}

// This is the actual CGEdges source Map[Parameter.In,Expr] value domain:
// zipped original method argument references and the separately created
// TypeAssertion of its receiver. Do not infer identity from Expr shape.
func scopedCGEdgesSubstitutionValueAdmitted(e Expr)bool{
    switch x:=e.(type){
    case *ParameterIn:return x!=nil
    case *TypeAssertion:return x!=nil
    default:return false
    }
}
func scopedCGEdgesSubstitutionValueSame(a,b Expr)(bool,bool){
    if !scopedCGEdgesSubstitutionValueAdmitted(a)||!scopedCGEdgesSubstitutionValueAdmitted(b){return false,false}
    return a==b,true
}
type SourceParameterInSubstitutions = scalachamp.Map[*ParameterIn,Expr]
func NewSourceParameterInSubstitutionOps()(*scalachamp.MapOps[*ParameterIn,Expr],bool){
    keys,ok:=scalachamp.NewOps(ScopedSourceParameterInHash,ScopedSourceParameterInEqual,ScopedSourceParameterInSame)
    if !ok{return nil,false}
    return scalachamp.NewMapOps(keys,scopedCGEdgesSubstitutionValueSame)
}

// Actual Node.replace source pattern guard replacements.contains(t)
// followed by replacements(t) only on guard success. The future actual
// Kiama/ClassTag rule must execute these two demands on the selected
// Parameter.In node, not a pointer-name map or arbitrary reflection.
func ScopedSourceParameterInReplacement(m SourceParameterInSubstitutions,p *ParameterIn)(Expr,bool,bool){
    present,known:=m.Contains(p)
    if !known{return nil,false,false}
    if !present{return nil,false,true}
    replacement,found,known:=m.Get(p)
    if !known||!found||!scopedCGEdgesSubstitutionValueAdmitted(replacement){return nil,false,false}
    return replacement,true,true
}
