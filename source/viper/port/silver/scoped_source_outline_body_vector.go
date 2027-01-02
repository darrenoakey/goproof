// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Selected source value/occurrence law at Gobra OutlinesImpl.scala85–88,
// Scala 2.13.18 Vector.scala36–40,196–209,351–379,400–412,435–439,
// 2099–2103 and 2214–2226. Independent representation of the selected
// Vector0/Vector1 facts; no general Scala Vector implementation.
package silver

import (
    "reflect"
    "gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourceoption"
)

// One nonzero source occurrence witness. Vector0 is canonical even
// across the two element types at these concrete constructors.
type scopedSourceOutlineVectorId struct{ marker byte }
var scopedSourceOutlineVector0=&scopedSourceOutlineVectorId{marker:1}
func scopedSourceOutlineMappedId(length int)*scopedSourceOutlineVectorId{
    if length==0{return scopedSourceOutlineVector0}
    return &scopedSourceOutlineVectorId{marker:1}
}

// Only actual source Vector.map constructor outputs at the selected
// prelude/ending sites. A native slice alone is not a reference witness.
type ScopedSourceOutlineStmtVector struct{
    id *scopedSourceOutlineVectorId
    values []Stmt
}
type ScopedSourceOutlineDeclVector struct{
    id *scopedSourceOutlineVectorId
    values []Declaration
}
func ScopedSourceOutlineMappedStmts(values []Stmt)(ScopedSourceOutlineStmtVector,bool){
    if len(values)>32{return ScopedSourceOutlineStmtVector{},false}
    for _,value:=range values{
        x,ok:=value.(*LocalVarAssign)
        if !ok||x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    }
    return ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(values)),append([]Stmt(nil),values...)},true
}
func ScopedSourceOutlineMappedDecls(values []Declaration)(ScopedSourceOutlineDeclVector,bool){
    if len(values)>32{return ScopedSourceOutlineDeclVector{},false}
    for _,value:=range values{
        x,ok:=value.(*LocalVarDecl)
        if !ok||x==nil||x.Self()!=x{return ScopedSourceOutlineDeclVector{},false}
    }
    return ScopedSourceOutlineDeclVector{scopedSourceOutlineMappedId(len(values)),append([]Declaration(nil),values...)},true
}

func(v ScopedSourceOutlineStmtVector)known()bool{
    return v.id!=nil&&len(v.values)<=32&&((len(v.values)==0)==(v.id==scopedSourceOutlineVector0))
}
func(v ScopedSourceOutlineDeclVector)known()bool{
    return v.id!=nil&&len(v.values)<=32&&((len(v.values)==0)==(v.id==scopedSourceOutlineVector0))
}

// Actual source CodeKindCompanion.sum initializes global at Vector0.
func ScopedSourceOutlineEmptyDeclVector()ScopedSourceOutlineDeclVector{
    return ScopedSourceOutlineDeclVector{scopedSourceOutlineVector0,nil}
}
// Actual selected Global(x) append on Vector0/Vector1 fitting WIDTH.
func(v ScopedSourceOutlineDeclVector)AppendLocalDecl(decl Declaration)(ScopedSourceOutlineDeclVector,bool){
    x,ok:=decl.(*LocalVarDecl)
    if !v.known()||len(v.values)>=32||!ok||x==nil||x.Self()!=x{return ScopedSourceOutlineDeclVector{},false}
    out:=make([]Declaration,len(v.values)+1)
    copy(out,v.values)
    out[len(v.values)]=x
    return ScopedSourceOutlineDeclVector{scopedSourceOutlineMappedId(len(out)),out},true
}
// Actual source Global append admits both selected Label declarations
// (Control Seq.empty=>Nil and MethodBodySeqn Vector.empty) in addition
// to the prior LocalVarDecl. The distinct Label invariant source
// witnesses are checked; Local/formal producers remain unchanged.
func scopedSourceOutlineGlobalDeclAdmitted(decl Declaration)bool{
    switch x:=decl.(type){
    case *LocalVarDecl:return x!=nil&&x.Self()==x
    case *Label:return ScopedSourceControlLabelBound(x)||ScopedSourceMethodReturnLabelBound(x)
    default:return false
    }
}
func(v ScopedSourceOutlineDeclVector)AppendGlobalDecl(decl Declaration)(ScopedSourceOutlineDeclVector,bool){
    if !v.known()||len(v.values)>=32||!scopedSourceOutlineGlobalDeclAdmitted(decl){return ScopedSourceOutlineDeclVector{},false}
    out:=make([]Declaration,len(v.values)+1)
    copy(out,v.values)
    out[len(v.values)]=decl
    return ScopedSourceOutlineDeclVector{scopedSourceOutlineMappedId(len(out)),out},true
}
func(v ScopedSourceOutlineDeclVector)MatchesGlobalDecls(decls []Declaration)bool{
    if !v.known()||len(v.values)!=len(decls){return false}
    for i,d:=range v.values{
        if !scopedSourceOutlineGlobalDeclAdmitted(d)||d!=decls[i]{return false}
    }
    return true
}
// Technical comparison of actual native projection against retained
// source element occurrences. No new vector identity is created.
func(v ScopedSourceOutlineDeclVector)MatchesLocalDecls(decls []Declaration)bool{
    if !v.known()||len(v.values)!=len(decls){return false}
    for i,d:=range v.values{
        x,ok:=d.(*LocalVarDecl)
        if !ok||x==nil||x.Self()!=x||d!=decls[i]{return false}
    }
    return true
}

// Actual writer Seqn's second source product is site-specific. Global
// declaration vectors may contain selected Label occurrences, while
// CodeSum Local remains LocalVarDecl-only and the other selected
// control sites have the canonical empty source declaration Vector.
func(v ScopedSourceOutlineDeclVector)matchesWriterDeclarations(site scopedSourceOutlineSeqnSite,decls []Declaration)bool{
    switch site{
    case scopedSourceOutlineMemberBlock,scopedSourceOutlineControlBlock:
        return v.MatchesGlobalDecls(decls)
    case scopedSourceOutlineCodeSumLocal,scopedSourceOutlineCodeSumCode,scopedSourceOutlineCodeSumUnit:
        return v.MatchesLocalDecls(decls)
    case scopedSourceOutlineControlBody,scopedSourceOutlineControlSeqns,scopedSourceOutlineControlToSeq,scopedSourceOutlineControlSeqnUnits,scopedSourceOutlineControlWhileNop,scopedSourceOutlineControlWhileBody,scopedSourceOutlineControlWhileOuter:
        return v.known()&&v.id==scopedSourceOutlineVector0&&len(decls)==0
    default:return false
    }
}

// Vector0.prepended or Vector1.prepended when length < WIDTH.
// Fresh Vector1, same existing elements, no arbitrary larger shape.
func(v ScopedSourceOutlineStmtVector)Prepend(stmt Stmt)(ScopedSourceOutlineStmtVector,bool){
    if !v.known()||len(v.values)>=32||stmt==nil{return ScopedSourceOutlineStmtVector{},false}
    // Only actual selected body.transform outputs can be retained;
    // reject unbound/copied/typed-nil statements before construction.
    switch x:=stmt.(type){
    case *Assert:
        if x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    case *Assume:
        if x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    case *Inhale:
        if x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    case *Exhale:
        if x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    case *LocalVarAssign:
        if x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    case *FieldAssign:
        if x==nil||x.Self()!=x{return ScopedSourceOutlineStmtVector{},false}
    case *Seqn:
        if !scopedSourceOutlineMemberBlockBound(x){return ScopedSourceOutlineStmtVector{},false}
    default:return ScopedSourceOutlineStmtVector{},false
    }
    out:=make([]Stmt,len(v.values)+1)
    copy(out[1:],v.values)
    out[0]=stmt
    return ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(out)),out},true
}

// Actual Vector.appendedAll knownSize 0 identity; Vector0.from(existing)
// identity; otherwise two nonempty Vector1s fitting WIDTH return fresh
// Vector1. Retain exact element order and actual selected occurrence.
func(v ScopedSourceOutlineStmtVector)Concat(suffix ScopedSourceOutlineStmtVector)(ScopedSourceOutlineStmtVector,bool){
    if !v.known()||!suffix.known()||len(v.values)+len(suffix.values)>32{return ScopedSourceOutlineStmtVector{},false}
    if len(suffix.values)==0{return v,true}
    if len(v.values)==0{return suffix,true}
    out:=make([]Stmt,len(v.values)+len(suffix.values))
    copy(out,v.values)
    copy(out[len(v.values):],suffix.values)
    return ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(out)),out},true
}

// Bound only at this actual selected constructor, not inferred later
// from a slice, Seqn pointer or ordinary ProductElements.
type scopedSourceOutlineSeqnSite uint8
const(
    scopedSourceOutlineGeneratedBody scopedSourceOutlineSeqnSite=iota+1
    scopedSourceOutlineMemberBlock
    scopedSourceOutlineCodeSumLocal
    scopedSourceOutlineCodeSumCode
    scopedSourceOutlineControlBody
    scopedSourceOutlineControlBlock
    scopedSourceOutlineControlSeqns
    scopedSourceOutlineControlToSeq
    scopedSourceOutlineCodeSumUnit
    scopedSourceOutlineControlSeqnUnits
    scopedSourceOutlineControlWhileNop
    scopedSourceOutlineControlWhileBody
    scopedSourceOutlineControlWhileOuter
    scopedSourceOutlineMethodBodyReturnSeqn
    scopedSourceOutlineMethodBodyInner
    scopedSourceOutlineMethodBodyBlock
)
type scopedSourceOutlineSeqnVectors struct{
    owner *Seqn
    statements ScopedSourceOutlineStmtVector
    declarations ScopedSourceOutlineDeclVector
    site scopedSourceOutlineSeqnSite
}
func ScopedSourceNewOutlineSeqn(statements ScopedSourceOutlineStmtVector,declarations ScopedSourceOutlineDeclVector,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !statements.known()||!declarations.known()||len(statements.values)==0{return nil,false}
    // Separate native projection from immutable retained source values.
    seqn:=NewSeqn(append([]Stmt(nil),statements.values...),append([]Declaration(nil),declarations.values...),pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineGeneratedBody}
    return seqn,true
}

// Actual source Some construction of the retained selected Seqn.
// The ordinary Option value is only a projection; the private cell
// remains reachable through the actual selected Method owner.
type ScopedSourceOutlineBodySome struct{ lower sourceoption.Option[*Seqn] }
func scopedSourceOutlineGeneratedBodyAdmitted(body *Seqn)bool{
    if ScopedSourceOutlineGeneratedLowerMarked(body){_,_,known:=ScopedSourceOutlineGeneratedLowerFields(body);return known}
    return scopedSourceOutlineSeqnBound(body)&&body.sourceOutlineVectors.site==scopedSourceOutlineGeneratedBody
}
func ScopedSourceMakeOutlineBodySome(body *Seqn)(ScopedSourceOutlineBodySome,bool){
    if !scopedSourceOutlineGeneratedBodyAdmitted(body){return ScopedSourceOutlineBodySome{},false}
    return ScopedSourceOutlineBodySome{lower:sourceoption.Some(body)},true
}
func(s ScopedSourceOutlineBodySome)Bound()bool{
    return s.lower.Known()&&s.lower.IsDefined()&&scopedSourceOutlineGeneratedBodyAdmitted(s.lower.Get())
}
func(s ScopedSourceOutlineBodySome)BoundTo(body *Seqn)bool{
    return s.Bound()&&s.lower.Get()==body
}
func(s ScopedSourceOutlineBodySome)Projection()(rt.Option[*Seqn],bool){
    if !s.Bound(){return rt.None[*Seqn](),false}
    return rt.Some(s.lower.Get()),true
}
func(s ScopedSourceOutlineBodySome)LowerSourceOption()(sourceoption.Option[*Seqn],bool){
    if !s.Bound(){return sourceoption.Option[*Seqn]{},false}
    return s.lower,true
}

// Verify the actual two original source vectors against their native
// projections without guessing source identity from slice addresses.
func scopedSourceOutlineSeqnBound(body *Seqn)bool{
    if body==nil||body.Self()!=body||body.sourceMethodBackAssignments!=nil||body.sourceDefaultMethodSeqn!=nil||body.sourceParsedSeqn!=nil||body.sourceOutlineGeneratedLower!=nil{return false}
    v:=body.sourceOutlineVectors
    if v==nil||v.owner!=body||!v.statements.known()||!v.declarations.known()||
        len(body.ss)!=len(v.statements.values)||len(body.scopedSeqnDeclarations)!=len(v.declarations.values){return false}
    for i,expected:=range v.statements.values{
        if body.ss[i]!=expected{return false}
    }
    for i,expected:=range v.declarations.values{
        if body.scopedSeqnDeclarations[i]!=expected{return false}
    }
    return true
}

// Actual formalArgs ++ formalReturns for the selected Vector0/1
// domain. The later labels List is canonical Nil, so ++ retains this
// actual occurrence after the real no-label traversal.
func(v ScopedSourceOutlineDeclVector)concat(suffix ScopedSourceOutlineDeclVector)(ScopedSourceOutlineDeclVector,bool){
    if !v.known()||!suffix.known()||len(v.values)+len(suffix.values)>32{return ScopedSourceOutlineDeclVector{},false}
    if len(suffix.values)==0{return v,true}
    if len(v.values)==0{return suffix,true}
    out:=make([]Declaration,len(v.values)+len(suffix.values))
    copy(out,v.values)
    copy(out[len(v.values):],suffix.values)
    return ScopedSourceOutlineDeclVector{scopedSourceOutlineMappedId(len(out)),out},true
}

// Actual MemberLevel.block selected direct-body source Stmt, not
// arbitrary native Seqn or source wrapper origin.
func ScopedSourceOutlineMemberBlockStmtAdmitted(stmt Stmt)bool{
    if x,ok:=stmt.(*If);ok{return scopedSourceControlIfBound(x)}
    return ScopedSourceControlToSeqStmtAdmitted(stmt)
}
// Selected fixed-product statements for actual non-Seqn toSeq.
func ScopedSourceControlToSeqStmtAdmitted(stmt Stmt)bool{
    switch x:=stmt.(type){
    case *Assert:return x!=nil&&x.Self()==x
    case *Assume:return x!=nil&&x.Self()==x
    case *Inhale:return x!=nil&&x.Self()==x
    case *Exhale:return x!=nil&&x.Self()==x
    case *LocalVarAssign:return x!=nil&&x.Self()==x
    case *FieldAssign:return x!=nil&&x.Self()==x
    case *Goto:return x!=nil&&x.Self()==x
    case *Label:return ScopedSourceControlLabelBound(x)
    default:return false
    }
}

// Actual Vector(codeStmt) constructor always fresh Vector1; source
// globals are the actual retained CodeSum global vector.
// This constructor's typed selected precondition is checked by the
// actual producer before reading original r metadata.
func ScopedSourceOutlineMemberBlockSeqn(stmt Stmt,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    return ScopedSourceOutlineMemberBlockSeqnWithGlobals(stmt,ScopedSourceOutlineEmptyDeclVector(),pos,info,trafo)
}
func ScopedSourceOutlineMemberBlockSeqnWithGlobals(stmt Stmt,declarations ScopedSourceOutlineDeclVector,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !ScopedSourceOutlineMemberBlockChildAdmitted(stmt)||!declarations.MatchesGlobalDecls(declarations.values){return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(1),[]Stmt{stmt}}
    seqn:=NewSeqn([]Stmt{stmt},append([]Declaration(nil),declarations.values...),pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineMemberBlock}
    return seqn,true
}

// Only the actual retained outer singleton/selected declarations
// MemberLevel.block product, optionally containing its actual inner site.
func scopedSourceOutlineMemberBlockBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineMemberBlock||len(v.statements.values)!=1||
        !ScopedSourceOutlineMemberBlockChildAdmitted(v.statements.values[0]){return false}
    return v.declarations.MatchesGlobalDecls(seqn.scopedSeqnDeclarations)
}

// Actual Rewritable.children lazy demand. The two first-list source
// Vector occurrences are known from the actual constructor, not
// rediscovered from native slice identity. The native product must
// still project precisely their retained statement and declaration values.
func scopedSourceOutlineWriterSeqnBound(seqn *Seqn)bool{
    return scopedSourceOutlineMemberBlockBound(seqn)||scopedSourceOutlineCodeSumSeqnBound(seqn)||scopedSourceOutlineCodeSumCodeSeqnBound(seqn)||scopedSourceControlBlockBound(seqn)||scopedSourceControlBodyBound(seqn)||scopedSourceControlSeqnsBound(seqn)||scopedSourceControlToSeqBound(seqn)||scopedSourceCodeSumUnitBound(seqn)||scopedSourceControlSeqnUnitsBound(seqn)||scopedSourceControlWhileNopBound(seqn)||scopedSourceControlWhileBodyBound(seqn)||scopedSourceControlWhileOuterBound(seqn)
}
func ScopedSourceOutlineMemberBlockAdmitted(seqn *Seqn)bool{
    return scopedSourceOutlineMemberBlockBound(seqn)
}
func scopedSourceOutlineMemberBlockChildren(seqn *Seqn)([]Stmt,bool){
    if !scopedSourceOutlineWriterSeqnBound(seqn){return nil,false}
    children:=seqn.Children()
    if len(children)!=2{return nil,false}
    ss,ok:=children[0].([]Stmt)
    retained:=seqn.sourceOutlineVectors.statements.values
    if !ok||len(ss)!=len(retained){return nil,false}
    for i,stmt:=range retained{if ss[i]!=stmt{return nil,false}}
    decls,ok:=children[1].([]Declaration)
    if !ok||!seqn.sourceOutlineVectors.declarations.matchesWriterDeclarations(seqn.sourceOutlineVectors.site,decls){return nil,false}
    return append([]Stmt(nil),retained...),true
}

type ScopedSourceOutlineMemberBlockProduct struct{
    owner *Seqn
    original *scopedSourceOutlineSeqnVectors
}
func ScopedSourceOutlineReadWriterSeqn(seqn *Seqn)(ScopedSourceOutlineMemberBlockProduct,[]Stmt,bool){
    stmt,known:=scopedSourceOutlineMemberBlockChildren(seqn)
    if !known{return ScopedSourceOutlineMemberBlockProduct{},nil,false}
    return ScopedSourceOutlineMemberBlockProduct{seqn,seqn.sourceOutlineVectors},stmt,true
}
func(p ScopedSourceOutlineMemberBlockProduct)bound()bool{
    return scopedSourceOutlineWriterSeqnBound(p.owner)&&p.original==p.owner.sourceOutlineVectors
}

type ScopedSourceOutlineMappedMemberBlock struct{
    product ScopedSourceOutlineMemberBlockProduct
    statements ScopedSourceOutlineStmtVector
    declarations ScopedSourceOutlineDeclVector
}

// Source Strategy maps the first actual statement Vector in order,
// retaining distinct outer/array source occurrence behavior.
// Second product declaration map follows separately, before actual
// withChildren equality.
func(p ScopedSourceOutlineMemberBlockProduct)childAdmitted(i int,stmt Stmt)bool{
    if !p.bound()||i<0||i>=len(p.original.statements.values){return false}
    // Keep the actual selected child site across a transformation.
    // MemberBlock can wrap CodeSum local/code, ControlSeqns, or
    // ControlBlock; ControlBlock wraps only ControlBody; ControlBody
    // may wrap ControlSeqns; ControlSeqns may wrap only CodeSum sites.
    // Actual selected finite source hierarchy, not arbitrary recursion.
    if original,inner:=p.original.statements.values[i].(*Seqn);inner{
        seqn,ok:=stmt.(*Seqn)
        if ScopedSourceMethodBackAssignmentsMarked(original){
            if !ok||p.original.site!=scopedSourceOutlineCodeSumCode||i!=len(p.original.statements.values)-1{return false}
            _,oldKnown:=ScopedSourceMethodBackAssignments(original)
            _,newKnown:=ScopedSourceMethodBackAssignments(seqn)
            return oldKnown&&newKnown
        }
        if !ok||!scopedSourceOutlineWriterSeqnBound(original)||!scopedSourceOutlineWriterSeqnBound(seqn)||original.sourceOutlineVectors.site!=seqn.sourceOutlineVectors.site{return false}
        switch p.original.site{
        case scopedSourceOutlineMemberBlock:
            return scopedSourceOutlineCodeSumSeqnBound(seqn)||scopedSourceOutlineCodeSumCodeSeqnBound(seqn)||scopedSourceControlBlockBound(seqn)||scopedSourceControlSeqnsBound(seqn)||scopedSourceControlWhileOuterBound(seqn)
        case scopedSourceOutlineControlBlock:
            return scopedSourceControlBodyBound(seqn)
        case scopedSourceOutlineControlBody:
            return scopedSourceControlSeqnsBound(seqn)||scopedSourceControlWhileOuterBound(seqn)
        case scopedSourceOutlineControlSeqns:
            return scopedSourceOutlineCodeSumSeqnBound(seqn)||scopedSourceOutlineCodeSumCodeSeqnBound(seqn)||scopedSourceControlWhileOuterBound(seqn)
        case scopedSourceOutlineControlSeqnUnits:
            return scopedSourceCodeSumUnitBound(seqn)
        case scopedSourceOutlineControlWhileBody:
            if i==0{return ScopedSourceOutlineMemberBlockChildAdmitted(seqn)}
            return i==2&&scopedSourceControlSeqnUnitsBound(seqn)
        case scopedSourceOutlineControlWhileOuter:
            if i==0{return scopedSourceCodeSumUnitBound(seqn)}
            return i==1&&scopedSourceControlSeqnUnitsBound(seqn)
        default:return false
        }
    }
    if original,ok:=p.original.statements.values[i].(*MethodCall);ok{
        if p.original.site!=scopedSourceOutlineCodeSumCode&&p.original.site!=scopedSourceOutlineCodeSumUnit{return false}
        got,ok:=stmt.(*MethodCall);if !ok{return false}
        _,_,oldKnown:=ScopedSourceMethodCallVectors(original)
        _,_,newKnown:=ScopedSourceMethodCallVectors(got)
        return oldKnown&&newKnown
    }
    switch p.original.site{
    case scopedSourceOutlineControlWhileBody:
        if i==1{post,ok:=stmt.(*If);return ok&&scopedSourceControlWhilePostIfBound(post)}
        return i==0&&ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
    case scopedSourceOutlineControlWhileOuter:
        loop,ok:=stmt.(*While)
        return i==2&&ok&&ScopedSourceControlWhileAdmitted(loop)
    case scopedSourceOutlineControlSeqnUnits:
        return false
    }
    return ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
}

// Actual Vector1.mapElems1 / mapElems1Rest: each callback returns, then
// compare original occurrence until first change; allocate/copy prefix
// at THAT change, then fill each later result without more occurrence
// comparisons. Fresh outer Vector1 at result even if all same;
// empty Vector0 map has no callbacks and retains canonical Vector0.
// One private cursor per actual retained source product map.
type ScopedSourceOutlineWriterStmtMap struct{
    self *ScopedSourceOutlineWriterStmtMap
    product ScopedSourceOutlineMemberBlockProduct
    index int
    changed []Stmt
    complete bool
}
func(p ScopedSourceOutlineMemberBlockProduct)BeginStatements()(*ScopedSourceOutlineWriterStmtMap,bool){
    if !p.bound(){return nil,false}
    m:=&ScopedSourceOutlineWriterStmtMap{product:p}
    m.self=m
    return m,true
}
func(m *ScopedSourceOutlineWriterStmtMap)Add(stmt Stmt)bool{
    if m==nil||m.self!=m||m.complete||!m.product.childAdmitted(m.index,stmt){return false}
    original:=m.product.original.statements.values
    i:=m.index
    if m.changed==nil&&original[i]!=stmt{
        m.changed=make([]Stmt,len(original))
        copy(m.changed[:i],original[:i])
    }
    if m.changed!=nil{m.changed[i]=stmt}
    m.index++
    return true
}
func(m *ScopedSourceOutlineWriterStmtMap)Result()(ScopedSourceOutlineMappedMemberBlock,bool){
    if m==nil||m.self!=m||m.complete||!m.product.bound()||m.index!=len(m.product.original.statements.values){return ScopedSourceOutlineMappedMemberBlock{},false}
    m.complete=true
    values:=m.product.original.statements.values
    if m.changed!=nil{values=m.changed}
    mapped:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(values)),values}
    return ScopedSourceOutlineMappedMemberBlock{product:m.product,statements:mapped},true
}
func(m ScopedSourceOutlineMappedMemberBlock)stmtBound()bool{
    if !m.product.bound()||!m.statements.known()||len(m.statements.values)!=len(m.product.original.statements.values){return false}
    // Actual Vector0.map returns canonical same occurrence and invokes
    // no callback. Nonempty Vector1 map returns a distinct outer Vector.
    if (len(m.statements.values)==0)!=(m.statements.id==m.product.original.statements.id){return false}
    for i,stmt:=range m.statements.values{if !m.product.childAdmitted(i,stmt){return false}}
    return true
}
// Actual second first-list Vector map begins after completion of
// the first statement Vector map. Retain actual declaration order.
func(m ScopedSourceOutlineMappedMemberBlock)DeclarationInputs()([]Declaration,bool){
    if !m.stmtBound()||m.declarations.id!=nil{return nil,false}
    return append([]Declaration(nil),m.product.original.declarations.values...),true
}
// Selected declaration rules are unmatched: each actual LocalVarDecl or
// source-owned canonical-Nil Global Label
// remains that same occurrence, after its source children demand.
// Vector0.map returns itself; nonempty Vector1.map allocates a fresh
// outer Vector while mapElems1 retains its unchanged backing array.
func(m ScopedSourceOutlineMappedMemberBlock)MapDeclarations(mapped []Declaration)(ScopedSourceOutlineMappedMemberBlock,bool){
    if !m.stmtBound()||m.declarations.id!=nil||!m.product.original.declarations.matchesWriterDeclarations(m.product.original.site,mapped){return ScopedSourceOutlineMappedMemberBlock{},false}
    original:=m.product.original.declarations
    m.declarations=ScopedSourceOutlineDeclVector{scopedSourceOutlineMappedId(len(original.values)),original.values}
    return m,true
}
func(m ScopedSourceOutlineMappedMemberBlock)bound()bool{
    if !m.stmtBound()||!m.declarations.known()||!m.product.original.declarations.matchesWriterDeclarations(m.product.original.site,m.declarations.values){return false}
    old:=m.product.original.declarations
    return (len(old.values)==0)==(m.declarations.id==old.id)
}
// Actual second Vector equality is demanded only after true first
// Vector equality. Both mapped declaration vectors have the same
// actual element occurrences; equal-length source Seq comparison
// therefore returns true without demanding declaration fields.
func(m ScopedSourceOutlineMappedMemberBlock)DeclarationsEqual()(bool,bool){
    if !m.bound(){return false,false}
    return true,true
}

// Actual withChildren repeats original lazy children read. On this
// retained Vector1 pair, Seq.equals compares actual ordered Stmts;
// second declaration Vector comparison follows only if equal.
// Actual selected caller uses the separately qualified source Stmt
// equality, never native pointer inequality to decide structural false.
func(m ScopedSourceOutlineMappedMemberBlock)ComparisonChildren()([]Stmt,[]Stmt,bool){
    if !m.bound(){return nil,nil,false}
    original,known:=scopedSourceOutlineMemberBlockChildren(m.product.owner)
    if !known{return nil,nil,false}
    return original,append([]Stmt(nil),m.statements.values...),true
}

// Called only on known structural difference after the complete
// source comparison. Actual source mirror lookup before getMetadata,
// typed product lists and same original metadata. Retain the actual
// mapped Vector occurrences at this new original class constructor.
func(m ScopedSourceOutlineMappedMemberBlock)RebuildChanged()(*Seqn,bool){
    if !m.bound(){return nil,false}
    original:=m.product.owner
    mirror:=RewritableObj.primaryConstructors(original)
    first:=[]any{append([]Stmt(nil),m.statements.values...),append([]Declaration(nil),m.declarations.values...)}
    second:=original.GetMetadata()
    if len(second)!=3{return nil,false}
    pos,pok:=second[0].(Position)
    info,iok:=second[1].(Info)
    trafo,tok:=second[2].(ErrorTrafo)
    if !pok||!iok||!tok||pos==nil||info==nil||trafo==nil{return nil,false}
    for _,v:=range []any{pos,info,trafo}{
        rv:=reflect.ValueOf(v)
        if rv.Kind()==reflect.Pointer&&rv.IsNil(){return nil,false}
    }
    seqn,ok:=mirror(append(first,second...)).(*Seqn)
    if !ok||seqn==nil{return nil,false}
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,m.statements,m.declarations,m.product.original.site}
    return seqn,true
}

// Actual selected CodeSum.asStatement nonempty local, empty code map.
// Vector0 :+ body creates fresh Vector1. Local is retained from sum.
func ScopedSourceOutlineCodeSumSeqn(body Stmt,local ScopedSourceOutlineDeclVector)(*Seqn,bool){
    if !ScopedSourceOutlineMemberBlockStmtAdmitted(body)||!local.known()||len(local.values)==0{return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(1),[]Stmt{body}}
    seqn:=NewSeqn([]Stmt{body},append([]Declaration(nil),local.values...),NoPosition,NoInfo,NoTrafos)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,local,scopedSourceOutlineCodeSumLocal}
    return seqn,true
}
func scopedSourceOutlineCodeSumSeqnBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineCodeSumLocal||len(v.statements.values)!=1||len(v.declarations.values)==0||!ScopedSourceOutlineMemberBlockStmtAdmitted(v.statements.values[0]){return false}
    for _,d:=range v.declarations.values{
        x,ok:=d.(*LocalVarDecl)
        if !ok||x==nil||x.Self()!=x{return false}
    }
    return true
}
// Actual MemberLevel.block Vector(codeStmt) may contain the genuine
// selected CodeSum local wrapper, not arbitrary native Seqn.
func ScopedSourceOutlineMemberBlockChildAdmitted(stmt Stmt)bool{
    if seqn,ok:=stmt.(*Seqn);ok{return scopedSourceOutlineCodeSumSeqnBound(seqn)||scopedSourceOutlineCodeSumCodeSeqnBound(seqn)||scopedSourceControlBlockBound(seqn)||scopedSourceControlSeqnsBound(seqn)||scopedSourceControlWhileOuterBound(seqn)||ScopedSourceDefaultMethodBodyAdmitted(seqn)}
    return ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
}

// Actual first-list Seqn fields, not lazy children, for source
// case-class equality of two selected retained writer occurrences.
func ScopedSourceOutlineWriterSeqnFields(seqn *Seqn)([]Stmt,[]Declaration,bool){
    if !scopedSourceOutlineWriterSeqnBound(seqn){return nil,nil,false}
    v:=seqn.sourceOutlineVectors
    return append([]Stmt(nil),v.statements.values...),append([]Declaration(nil),v.declarations.values...),true
}

// Actual selected CodeSum map after CallEncoding.write: an original
// marked MethodCall is a Code Statement, not a generic fixed Stmt.
// The final appended Seqn is a distinct backassignment source site,
// never admitted as the source Code element just from its native type.
func scopedSourceOutlineCodeElementAdmitted(stmt Stmt)bool{
    if call,ok:=stmt.(*MethodCall);ok{
        _,_,known:=ScopedSourceMethodCallVectors(call)
        return known
    }
    return ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
}
func ScopedSourceOutlineCodeBodyAdmitted(stmt Stmt)bool{
    if seqn,ok:=stmt.(*Seqn);ok&&ScopedSourceMethodBackAssignmentsMarked(seqn){
        _,known:=ScopedSourceMethodBackAssignments(seqn)
        return known
    }
    return ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
}

// Actual selected nonempty Code Vector1.map results; the Code wrappers
// and output Stmts are distinct source classes, so mapElems1 allocates
// a fresh array at the first callback result, then a fresh Vector1.
func ScopedSourceOutlineMappedCodeStmts(values []Stmt)(ScopedSourceOutlineStmtVector,bool){
    if len(values)==0||len(values)>32{return ScopedSourceOutlineStmtVector{},false}
    for _,stmt:=range values{if !scopedSourceOutlineCodeElementAdmitted(stmt){return ScopedSourceOutlineStmtVector{},false}}
    return ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(values)),append([]Stmt(nil),values...)},true
}
// Original CodeSum.asStatement nonempty Code map :+ body: selected
// Vector1 appended fitting WIDTH, then actual Seqn at default metadata.
func ScopedSourceOutlineCodeSumCodeSeqn(mapped ScopedSourceOutlineStmtVector,body Stmt,local ScopedSourceOutlineDeclVector)(*Seqn,bool){
    if !mapped.known()||len(mapped.values)==0||len(mapped.values)>=32||!local.known()||!ScopedSourceOutlineCodeBodyAdmitted(body){return nil,false}
    for _,stmt:=range mapped.values{if !scopedSourceOutlineCodeElementAdmitted(stmt){return nil,false}}
    out:=make([]Stmt,len(mapped.values)+1)
    copy(out,mapped.values)
    out[len(mapped.values)]=body
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(out)),out}
    seqn:=NewSeqn(append([]Stmt(nil),out...),append([]Declaration(nil),local.values...),NoPosition,NoInfo,NoTrafos)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,local,scopedSourceOutlineCodeSumCode}
    return seqn,true
}
func scopedSourceOutlineCodeSumCodeSeqnBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineCodeSumCode||len(v.statements.values)<2{return false}
    for _,stmt:=range v.statements.values[:len(v.statements.values)-1]{if !scopedSourceOutlineCodeElementAdmitted(stmt){return false}}
    if !ScopedSourceOutlineCodeBodyAdmitted(v.statements.values[len(v.statements.values)-1]){return false}
    for _,decl:=range v.declarations.values{
        x,ok:=decl.(*LocalVarDecl)
        if !ok||x==nil||x.Self()!=x{return false}
    }
    return true
}

// Exact selected nonempty CodeSum wrapper retained at its constructor.
func ScopedSourceOutlineCodeSumCodeAdmitted(stmt Stmt)bool{
    seqn,ok:=stmt.(*Seqn)
    return ok&&scopedSourceOutlineCodeSumCodeSeqnBound(seqn)
}

// Actual selected ControlEncoding Block yield vu.seqn(vBody), where
// vBody is Writer.sequence's source Vector of completed statement
// results. Only the fixed selected Stmt products are admitted, and
// only the Vector0/Vector1 width. Vector0 canonical, nonempty fresh;
// original ViperUtil.seqn second product is canonical Vector.empty.
func ScopedSourceControlBodySeqn(stmts []Stmt,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if len(stmts)>32{return nil,false}
    for _,stmt:=range stmts{if !scopedSourceControlBodyChildAdmitted(stmt){return nil,false}}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(stmts)),append([]Stmt(nil),stmts...)}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn(append([]Stmt(nil),stmts...),nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlBody}
    return seqn,true
}
func scopedSourceControlBodyBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineControlBody||len(v.declarations.values)!=0{return false}
    for _,stmt:=range v.statements.values{if !scopedSourceControlBodyChildAdmitted(stmt){return false}}
    return true
}
func ScopedSourceControlBodyAdmitted(stmt Stmt)bool{
    seqn,ok:=stmt.(*Seqn)
    return ok&&scopedSourceControlBodyBound(seqn)
}
// Actual direct-body CodeLevel.block wraps the original selected body
// via Vector(codeStmt), reusing actual CodeSum global vector and r metadata.
func ScopedSourceControlBlockSeqn(body Stmt,globals ScopedSourceOutlineDeclVector,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !ScopedSourceControlBodyAdmitted(body)||!globals.MatchesGlobalDecls(globals.values){return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(1),[]Stmt{body}}
    seqn:=NewSeqn([]Stmt{body},append([]Declaration(nil),globals.values...),pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,globals,scopedSourceOutlineControlBlock}
    return seqn,true
}
func scopedSourceControlBlockBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineControlBlock||len(v.statements.values)!=1||!ScopedSourceControlBodyAdmitted(v.statements.values[0]){return false}
    return v.declarations.MatchesGlobalDecls(seqn.scopedSeqnDeclarations)
}

// Selected actual CodeLevel.seqns result children: direct fixed Stmt
// or actual CodeSum local/code wrapper. Do not accept recursive
// ControlSeqns/ControlBlock nesting without their separate source site.
func scopedSourceControlSeqnsChildAdmitted(stmt Stmt)bool{
    if seqn,ok:=stmt.(*Seqn);ok{return scopedSourceOutlineCodeSumSeqnBound(seqn)||scopedSourceOutlineCodeSumCodeSeqnBound(seqn)||scopedSourceControlWhileOuterBound(seqn)}
    return ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
}
func ScopedSourceControlSeqnsSeqn(stmts []Stmt)(*Seqn,bool){
    if len(stmts)>32{return nil,false}
    for _,stmt:=range stmts{if !scopedSourceControlSeqnsChildAdmitted(stmt){return nil,false}}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(len(stmts)),append([]Stmt(nil),stmts...)}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn(append([]Stmt(nil),stmts...),nil,NoPosition,NoInfo,NoTrafos)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlSeqns}
    return seqn,true
}
func scopedSourceControlSeqnsBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    if v.site!=scopedSourceOutlineControlSeqns||len(v.declarations.values)!=0{return false}
    for _,stmt:=range v.statements.values{if !scopedSourceControlSeqnsChildAdmitted(stmt){return false}}
    return true
}
func scopedSourceControlBodyChildAdmitted(stmt Stmt)bool{
    if seqn,ok:=stmt.(*Seqn);ok{return scopedSourceControlSeqnsBound(seqn)||scopedSourceControlWhileOuterBound(seqn)}
    return ScopedSourceOutlineMemberBlockStmtAdmitted(stmt)
}

// Actual non-Seqn ViperUtil.toSeq constructor. Only fixed Stmt source
// family, fresh singleton Vector and canonical empty declarations.
func ScopedSourceControlToSeqSeqn(stmt Stmt,pos Position,info Info,trafo ErrorTrafo)(*Seqn,bool){
    if !ScopedSourceControlToSeqStmtAdmitted(stmt){return nil,false}
    statements:=ScopedSourceOutlineStmtVector{scopedSourceOutlineMappedId(1),[]Stmt{stmt}}
    declarations:=ScopedSourceOutlineEmptyDeclVector()
    seqn:=NewSeqn([]Stmt{stmt},nil,pos,info,trafo)
    seqn.sourceOutlineVectors=&scopedSourceOutlineSeqnVectors{seqn,statements,declarations,scopedSourceOutlineControlToSeq}
    return seqn,true
}
func scopedSourceControlToSeqBound(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    v:=seqn.sourceOutlineVectors
    return v.site==scopedSourceOutlineControlToSeq&&len(v.statements.values)==1&&len(v.declarations.values)==0&&ScopedSourceControlToSeqStmtAdmitted(v.statements.values[0])
}

// Actual If construction witness (not inferred from concrete fields
// alone). Branches retain their original source Seqn occurrences.
// Shallow branch owner check only: recursive child qualification occurs
// at the actual later source transform, not during If construction.
type scopedSourceOutlineIfOwner struct{
    owner *If
    cond Exp
    thn,els *Seqn
    whilePost bool // actual ControlEncoding.While cpost site
}
func scopedSourceControlIfBranchOwner(seqn *Seqn)bool{
    if !scopedSourceOutlineSeqnBound(seqn){return false}
    switch seqn.sourceOutlineVectors.site{
    case scopedSourceOutlineControlToSeq,scopedSourceOutlineControlBody,scopedSourceOutlineControlBlock,
        scopedSourceOutlineControlSeqns,scopedSourceOutlineCodeSumLocal,scopedSourceOutlineCodeSumCode,scopedSourceOutlineControlWhileOuter:
        return true
    default:return false
    }
}
func ScopedSourceNewControlIf(cond Exp,thn,els *Seqn,pos Position,info Info,trafo ErrorTrafo)(*If,bool){
    if !scopedSourceOutlineLabelNode(cond)||!scopedSourceControlIfBranchOwner(thn)||!scopedSourceControlIfBranchOwner(els){return nil,false}
    stmt:=NewIf(cond,thn,els,pos,info,trafo)
    stmt.sourceOutlineIf=&scopedSourceOutlineIfOwner{stmt,cond,thn,els,false}
    return stmt,true
}
func scopedSourceControlIfBound(stmt *If)bool{
    if stmt==nil||stmt.Self()!=stmt{return false}
    witness:=stmt.sourceOutlineIf
    if witness==nil||witness.owner!=stmt||witness.cond!=stmt.cond||witness.thn!=stmt.thn||witness.els!=stmt.els||
        !scopedSourceOutlineLabelNode(stmt.cond){return false}
    if witness.whilePost{return scopedSourceCodeSumUnitBound(stmt.thn)&&scopedSourceControlWhileNopBound(stmt.els)}
    return scopedSourceControlIfBranchOwner(stmt.thn)&&scopedSourceControlIfBranchOwner(stmt.els)
}

// Actual selected If witness, not arbitrary native concrete If.
func ScopedSourceControlIfAdmitted(stmt *If)bool{return scopedSourceControlIfBound(stmt)}
