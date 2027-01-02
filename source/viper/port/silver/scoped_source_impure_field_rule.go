// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ImpureAssumeRewriter.scala35–66 actual mutable resource context,
// source selected FieldAccessPredicate rule and independent getters.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceAssumeResourceContext struct{
 table *scalachamp.SourceMutableLookupMap[Resource,sourcewriterlist.List[*sourceAssumeFrame]]
}
type sourceAssumeResourceBinding struct{key Resource;frames sourcewriterlist.List[*sourceAssumeFrame]}
func sourceAssumeResourceKnown(r Resource)bool{
 switch x:=r.(type){
 case *Field:return sourceParsedProductAdmitted(x)
 case *Predicate:
    f,known:=sourceParsedPredicateFields(x);return known&&!f.partial
 }
 return false
}
func sourceAssumeResources()(*sourceAssumeResourceContext,bool){
 keys,known:=scalachamp.NewOps(
    func(r Resource)(uint32,bool){
        if !sourceAssumeResourceKnown(r){return 0,false}
        switch x:=r.(type){
        case *Field:return ScopedSourceFunctionChildHash(x)
        case *Predicate:return uint32(x.HashCode()),true
        }
        return 0,false
    },
    func(a,b Resource)(bool,bool){
        if !sourceAssumeResourceKnown(a)||!sourceAssumeResourceKnown(b){return false,false}
        return sourceParsedNodeEqual(a,b)
    },
    func(a,b Resource)(bool,bool){if !sourceAssumeResourceKnown(a)||!sourceAssumeResourceKnown(b){return false,false};return a==b,true},
 )
 if !known{return nil,false}
 table,known:=scalachamp.NewSourceMutableLookupMap[Resource,sourcewriterlist.List[*sourceAssumeFrame]](keys)
 if !known{return nil,false}
 return &sourceAssumeResourceContext{table},true
}
func(c *sourceAssumeResourceContext)getOrElse(key Resource)(sourcewriterlist.List[*sourceAssumeFrame],bool){
 var no sourcewriterlist.List[*sourceAssumeFrame]
 if c==nil||c.table==nil{return no,false}
 value,found,known:=c.table.Get(key);if !known{return no,false}
 if !found{return sourcewriterlist.Nil[*sourceAssumeFrame](),true}
 return value,value.Known()
}
func(c *sourceAssumeResourceContext)addOne(key Resource,frames sourcewriterlist.List[*sourceAssumeFrame])bool{
 if c==nil||c.table==nil||!frames.Known(){return false}
 // Original arrow creates a fresh pair before mutable Map.addOne.
 p:=&sourceAssumeResourceBinding{key,frames}
 return c.table.AddOne(p.key,p.frames)
}
func sourceAssumeInsideWand(ancestors sourcewriterlist.List[Node])(bool,bool){
 if !ancestors.Known(){return false,false}
 b:=false
 ancestors.Each(func(n Node){if !b{_,b=n.(*MagicWand)}})
 return b,true
}
func sourceAssumeFieldLoc(fap *FieldAccessPredicate)(*FieldAccess,bool){
 x,ok:=fap.Loc().(*FieldAccess)
 return x,ok&&x!=nil&&x.Self()==x
}
func(o *ImpureAssumeRewriterT)sourceAssumeFieldRule(fap *FieldAccessPredicate,condition Exp,ancestors sourcewriterlist.List[Node],context *sourceAssumeResourceContext,state *sourceImpureAssumeState,simplify func(Exp)(Exp,bool))(Exp,bool){
 if _,known:=ScopedSourceAccessPermissionOption(fap);!known{return nil,false}
 inside,known:=sourceAssumeInsideWand(ancestors);if !known{return nil,false}
 dummy:=NewLocalVar("__iar__dummy",Ref,NoPosition,NoInfo,NoTrafos)
 loc,known:=sourceAssumeFieldLoc(fap);if !known{return nil,false}
 eq:=NewEqCmp(loc.Rcv(),dummy,NoPosition,NoInfo,NoTrafos)
 c:=NewAnd(condition,eq,NoPosition,NoInfo,NoTrafos)
 args:=SourceDomainSeqList(sourcewriterlist.Literal[Exp](dummy))
 frame:=&sourceAssumeFrame{&sourceAssumeFrameCondition{condition:c,args:args},fap.Perm()}
 loc,known=sourceAssumeFieldLoc(fap);if !known{return nil,false}
 old,known:=context.getOrElse(loc.Field());if !known{return nil,false}
 loc,known=sourceAssumeFieldLoc(fap);if !known{return nil,false}
 // Original repeated loc.field before oldCtxFrames :+ newCtxFrame.
 key:=loc.Field()
 frames:=sourcewriterlist.AppendOne(old,frame)
 if !context.addOne(key,frames){return nil,false}
 if inside{return fap,true}
 loc,known=sourceAssumeFieldLoc(fap);if !known{return nil,false}
 cp:=NewCurrentPerm(loc,fap.Pos(),fap.Info(),fap.ErrT())
 loc,known=sourceAssumeFieldLoc(fap);if !known{return nil,false}
 rcv:=SourceDomainSeqList(sourcewriterlist.Literal[Exp](loc.Rcv()))
 return o.sourceGeneratePermUsingFunc(state,old,rcv,fap.Perm(),cp,sourceoption.None[Exp](),simplify)
}
