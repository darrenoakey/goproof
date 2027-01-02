// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual DesugarWriter seqn/blockV and Desugar selected PSeq/PBlock
// producer fields, Program.scala Block/Seqn first-list products.
package internal
import(
    "reflect"
    "gobra-direct/reporting"
    "gobra-direct/util"
)
type sourceWriterNodeVectorOwner[A Node]struct{
    self Node
    vector SourceDesugarResultVector[A]
}
func sourceWriterNodeRef(a,b Node)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Type()==y.Type()&&x.Kind()==reflect.Pointer&&
        !x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func sourceWriterNodeVector[A Node](o *sourceWriterNodeVectorOwner[A],self Node,native []A)(SourceDesugarResultVector[A],bool){
    if o==nil||o.self!=self||!o.vector.known()||o.vector.Len()!=len(native){return SourceDesugarResultVector[A]{},false}
    for i,value:=range native{if !sourceWriterNodeRef(o.vector.At(i),value){return SourceDesugarResultVector[A]{},false}}
    return o.vector,true
}
func sourceWriterNodeVectorProduct[A Node](o *sourceWriterNodeVectorOwner[A],self Node,native []A)(any,bool){
    if o==nil{return native,true}
    v,known:=sourceWriterNodeVector(o,self,native);if !known{return nil,false}
    return v,true
}
func sourceWriterNodeVectorEqual[A Node](a,b SourceDesugarResultVector[A])(bool,bool){
    same,known:=SourceDesugarResultVectorSame(a,b);if !known||same{return same,known}
    if a.Len()!=b.Len(){return false,true}
    for i,x:=range a.retainedValues(){
        equal,known:=ScopedCGNodeEqual(x,b.At(i));if !known||!equal{return equal,known}
    }
    return true,true
}
func sourceWriterNodeVectorHash[A Node](v SourceDesugarResultVector[A])(uint32,bool){
    if !v.known(){return 0,false}
    hashes:=make([]uint32,0,v.Len())
    for _,x:=range v.retainedValues(){h,known:=ScopedCGNodeHash(x);if !known{return 0,false};hashes=append(hashes,h)}
    return util.ScalaVectorValueHash(hashes),true
}
func NewSourceWriterSeqn(stmts SourceDesugarResultVector[Stmt],info reporting.ParserInfo)*Seqn{
    p:=NewSeqn(stmts.Values(),info)
    p.sourceWriterStmts=&sourceWriterNodeVectorOwner[Stmt]{self:p,vector:stmts}
    return p
}
func NewSourceWriterBlock(decls SourceDesugarResultVector[BlockDeclaration],stmts SourceDesugarResultVector[Stmt],info reporting.ParserInfo)*Block{
    p:=NewBlock(decls.Values(),stmts.Values(),info)
    p.sourceWriterDecls=&sourceWriterNodeVectorOwner[BlockDeclaration]{self:p,vector:decls}
    p.sourceWriterStmts=&sourceWriterNodeVectorOwner[Stmt]{self:p,vector:stmts}
    return p
}

func NewSourceWriterMethodBodySeqn(stmts SourceDesugarResultVector[Stmt],info reporting.ParserInfo)*MethodBodySeqn{
    p:=NewMethodBodySeqn(stmts.Values(),info)
    p.sourceWriterStmts=&sourceWriterNodeVectorOwner[Stmt]{self:p,vector:stmts}
    return p
}
func NewSourceWriterMethodBody(decls SourceDesugarResultVector[BlockDeclaration],seqn *MethodBodySeqn,post SourceDesugarResultVector[Stmt],info reporting.ParserInfo)*MethodBody{
    if seqn==nil{panic(sourceDesugarResultVectorUnavailable{})}
    if _,known:=sourceWriterNodeVector(seqn.sourceWriterStmts,seqn,seqn.Stmts);!known{panic(sourceDesugarResultVectorUnavailable{})}
    p:=NewMethodBody(decls.Values(),seqn,post.Values(),info)
    p.sourceWriterDecls=&sourceWriterNodeVectorOwner[BlockDeclaration]{self:p,vector:decls}
    p.sourceWriterPost=&sourceWriterNodeVectorOwner[Stmt]{self:p,vector:post}
    p.sourceWriterSeqn=seqn
    return p
}
func sourceWriterMethodBodyMarked(x *MethodBody)bool{
    return x.sourceWriterDecls!=nil||x.sourceWriterPost!=nil||x.sourceWriterSeqn!=nil
}
func sourceWriterMethodBodySeqnKnown(x *MethodBody)bool{
    if x.sourceWriterSeqn==nil||x.Seqn!=x.sourceWriterSeqn{return false}
    _,known:=sourceWriterNodeVector(x.Seqn.sourceWriterStmts,x.Seqn,x.Seqn.Stmts)
    return known
}

// Actual selected ControlEncoding extractor/read sites. Marker presence
// is distinct from qualification: marked invalid never falls back.
func(x *Block)ScopedSourceWriterMarked()bool{return x!=nil&&(x.sourceWriterDecls!=nil||x.sourceWriterStmts!=nil)}
func(x *Block)ScopedSourceWriterVectors()(SourceDesugarResultVector[BlockDeclaration],SourceDesugarResultVector[Stmt],bool){
    if x==nil{return SourceDesugarResultVector[BlockDeclaration]{},SourceDesugarResultVector[Stmt]{},false}
    decls,known:=sourceWriterNodeVector(x.sourceWriterDecls,x,x.Decls);if !known{return SourceDesugarResultVector[BlockDeclaration]{},SourceDesugarResultVector[Stmt]{},false}
    stmts,known:=sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts);if !known{return SourceDesugarResultVector[BlockDeclaration]{},SourceDesugarResultVector[Stmt]{},false}
    return decls,stmts,true
}
func(x *Seqn)ScopedSourceWriterMarked()bool{return x!=nil&&x.sourceWriterStmts!=nil}
func(x *Seqn)ScopedSourceWriterStmts()(SourceDesugarResultVector[Stmt],bool){
    if x==nil{return SourceDesugarResultVector[Stmt]{},false}
    return sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts)
}
func(x *MethodBodySeqn)ScopedSourceWriterMarked()bool{return x!=nil&&x.sourceWriterStmts!=nil}
func(x *MethodBodySeqn)ScopedSourceWriterStmts()(SourceDesugarResultVector[Stmt],bool){
    if x==nil{return SourceDesugarResultVector[Stmt]{},false}
    return sourceWriterNodeVector(x.sourceWriterStmts,x,x.Stmts)
}
func(x *MethodBody)ScopedSourceWriterMarked()bool{return x!=nil&&sourceWriterMethodBodyMarked(x)}
func(x *MethodBody)ScopedSourceWriterDecls()(SourceDesugarResultVector[BlockDeclaration],bool){
    if x==nil{return SourceDesugarResultVector[BlockDeclaration]{},false}
    return sourceWriterNodeVector(x.sourceWriterDecls,x,x.Decls)
}
func(x *MethodBody)ScopedSourceWriterSeqn()(*MethodBodySeqn,bool){
    if x==nil||!sourceWriterMethodBodySeqnKnown(x){return nil,false}
    return x.Seqn,true
}
func(x *MethodBody)ScopedSourceWriterPost()(SourceDesugarResultVector[Stmt],bool){
    if x==nil{return SourceDesugarResultVector[Stmt]{},false}
    return sourceWriterNodeVector(x.sourceWriterPost,x,x.Postprocessing)
}

// Actual selected CGEdges MethodCall: the fresh result-parameter map
// Vector and covariantly widened original method argument Vector.
func NewSourceMethodCall(targets SourceDesugarResultVector[*LocalVar],recv Expr,meth *MethodProxy,args SourceDesugarResultVector[Expr],info reporting.ParserInfo)*MethodCall{
    p:=NewMethodCall(targets.Values(),recv,meth,args.Values(),info)
    p.sourceCallTargets=&sourceWriterNodeVectorOwner[*LocalVar]{self:p,vector:targets}
    p.sourceCallArgs=&sourceWriterNodeVectorOwner[Expr]{self:p,vector:args}
    return p
}
func(x *MethodCall)ScopedSourceCallVectorsMarked()bool{return x!=nil&&(x.sourceCallTargets!=nil||x.sourceCallArgs!=nil)}
func(x *MethodCall)ScopedSourceCallVectors()(SourceDesugarResultVector[*LocalVar],SourceDesugarResultVector[Expr],bool){
    if x==nil{return SourceDesugarResultVector[*LocalVar]{},SourceDesugarResultVector[Expr]{},false}
    targets,known:=sourceWriterNodeVector(x.sourceCallTargets,x,x.Targets)
    if !known{return SourceDesugarResultVector[*LocalVar]{},SourceDesugarResultVector[Expr]{},false}
    args,known:=sourceWriterNodeVector(x.sourceCallArgs,x,x.Args)
    if !known{return SourceDesugarResultVector[*LocalVar]{},SourceDesugarResultVector[Expr]{},false}
    return targets,args,true
}
