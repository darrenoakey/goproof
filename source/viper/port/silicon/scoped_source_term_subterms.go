// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Term.subterms lazy and state.utils.subterms selected List.
package silicon
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceSelectedSubtermsOwner struct{self Term;base *TermBase;terms sourcewriterlist.List[Term]}
func sourceSelectedSubtermsCompute(t Term,utilsModule func()bool)(sourcewriterlist.List[Term],bool){
    var no sourcewriterlist.List[Term]
    if !sourceSelectedTermKnown(t)||utilsModule==nil||!utilsModule(){return no,false}
    // Original Symbol/Literal before binary and Application.
    switch x:=t.(type){
    case *Var,*IntLiteral,*TrueObjT,*FalseObjT,*UnitObjT:return sourcewriterlist.Nil[Term](),true
    case *And:return x.sourceAnd.members.terms,true
    case *Implies:return sourcewriterlist.Literal[Term](x.P0(),x.P1()),true
    case *BuiltinEquals:
        return sourcewriterlist.Literal[Term](x.P0(),x.P1()),true
    case *CustomEquals:
        return sourcewriterlist.Literal[Term](x.P0(),x.P1()),true
    case *App:return x.sourceApp.members.args,true
    };return no,false
}
func sourceSelectedSubterms(t Term,utilsModule func()bool)(sourcewriterlist.List[Term],bool){
    var no sourcewriterlist.List[Term];var b *TermBase
    if !sourceSelectedTermKnown(t){return no,false}
    switch x:=t.(type){case *Var:b=&x.TermBase;case *IntLiteral:b=&x.TermBase;case *TrueObjT:b=&x.TermBase;case *FalseObjT:b=&x.TermBase;case *UnitObjT:b=&x.TermBase;case *App:b=&x.TermBase;case *And:b=&x.TermBase;case *Implies:b=&x.TermBase;case *BuiltinEquals:b=&x.TermBase;case *CustomEquals:b=&x.TermBase;default:return no,false}
    if !sourceSelectedTermKnown(t)||b.Self()!=t{return no,false}
    native,k:=b.subterms.GetQualified(func()([]Term,bool){
        list,k:=sourceSelectedSubtermsCompute(t,utilsModule);if !k{return nil,false}
        b.sourceSubterms=&sourceSelectedSubtermsOwner{self:t,base:b,terms:list}
        return list.Values(),true
    },func(raw []Term)bool{
        o:=b.sourceSubterms;if o==nil||o.self!=t||o.base!=b||!o.terms.Known()||len(raw)!=o.terms.Len(){return false}
        i:=0;return sourcewriterlist.Forall(o.terms,func(t Term)bool{same:=sourceSelectedTermKnown(t)&&t==raw[i];i++;return same})
    })
    if !k||b.sourceSubterms==nil||len(native)!=b.sourceSubterms.terms.Len(){return no,false}
    return b.sourceSubterms.terms,true
}
