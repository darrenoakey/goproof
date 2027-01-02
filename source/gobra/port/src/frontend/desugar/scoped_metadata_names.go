// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Desugar.scala:5158-5164,5252-5274,5324-5379.
// Dormant concrete source metadata and name queries; no lowering activation.
package desugar

import (
    "fmt"
    "strings"
    "unicode/utf8"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/reporting"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

func scopedDesugarPositions(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl) (*ast.PositionManager,bool) {
    if s==nil||!owner.ScopedTypeInfoReadyFor(generation,nil){return nil,false}
    pkg,ok:=owner.ScopedDesugarOriginalPackageIn(s)
    if !ok||pkg.Positions==nil||pkg.Positions.Positions==nil{return nil,false}
    return pkg.Positions,true
}

// Source meta's strict operation order: start.get, finish.get, translate,
// substring.get. Missing source positions are the actual None.get, not
// a generic violation or invented metadata. The manager and node are the
// original source objects of this generation, including foreign owners.
func scopedDesugarMeta(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,n ast.PNode) (*reporting.ParserSingle,bool) {
    pom,ok:=scopedDesugarPositions(s,generation,owner)
    if !ok||n==nil{return nil,false}
    start,found:=pom.Positions.GetStart(n)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    finish,found:=pom.Positions.GetFinish(n)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    pos:=pom.Translate(start,finish)
    tag,found:=pom.Positions.Substring(start,finish)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    return reporting.NewParserSingle(n,reporting.Origin{Pos:pos,SourceTag:tag}),true
}

// NameManager relative position arithmetic is Scala Int subtraction:
// wrapping 32-bit differences, followed by replacing each '-' with '_'.
// Refuse an out-of-domain native line/column instead of truncating it.
func scopedRelativePositionName(left,right sourcebase.Position) (string,bool) {
    for _,x:=range []int{left.Line,left.Column,right.Line,right.Column}{
        if int(int32(x))!=x{return "",false}
    }
    line:=int32(left.Line)-int32(right.Line)
    col:=int32(left.Column)-int32(right.Column)
    return strings.ReplaceAll(fmt.Sprintf("L$%d$%d",line,col),"-","_"),true
}

func (m *nameManager) scopedRelativeId(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,n ast.PNode) (string,bool) {
    pom,ok:=scopedDesugarPositions(s,generation,owner)
    if !ok||n==nil{return "",false}
    left,found:=pom.Positions.GetStart(n)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    // Source forces the node position BEFORE the codeRoot attribute.
    root:=owner.ScopedCodeRootIn(s,n)
    right,found:=pom.Positions.GetStart(root)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    return scopedRelativePositionName(left,right)
}

func (m *nameManager) scopedRelativeIdEnclosingFuncOrMethodDecl(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,n ast.PNode) (string,bool) {
    pom,ok:=scopedDesugarPositions(s,generation,owner)
    if !ok||n==nil{return "",false}
    left,found:=pom.Positions.GetStart(n)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    enclosing,found:=owner.ScopedEnclosingFunctionOrMethodIn(s,n)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    right,found:=pom.Positions.GetStart(enclosing)
    if !found{panic(rt.NewNoSuchElementException("None.get"))}
    return scopedRelativePositionName(left,right)
}

func (m *nameManager) scopedContinueLabel(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,loop ast.PGeneralForStmt) (string,bool) {
    id,ok:=m.scopedRelativeId(s,generation,owner,loop)
    if !ok{return "",false}
    return id+"$Continue",true
}
func (m *nameManager) scopedBreakLabel(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,loop ast.PGeneralForStmt) (string,bool) {
    id,ok:=m.scopedRelativeId(s,generation,owner,loop)
    if !ok{return "",false}
    return id+"$Break",true
}

// Source pattern val Some(loop) = ... is a MatchError on None, distinct
// from Option.get. None is the known Scala singleton; its message has no
// dynamic rendering side effect. Keep the existing typed native carrier
// and the exact source class name rather than its Go generic type name.
func scopedRequiredLoop(s *sourcebase.AttributeScope,owner *implementation.TypeInfoImpl,n ast.PNode,label ast.SourceAstOption[*ast.PLabelUse]) ast.PGeneralForStmt {
    var loop ast.PGeneralForStmt
    var found bool
    if label.IsDefined(){
        loop,found=owner.ScopedEnclosingLabeledLoopNodeIn(s,label.Get(),n)
    }else{
        loop,found=owner.ScopedEnclosingLoopNodeIn(s,n)
    }
    if !found{
        err:=rt.NewMatchError(rt.None[ast.PGeneralForStmt]())
        err.Msg="None (of class scala.None$)"
        panic(err)
    }
    return loop
}

func (m *nameManager) scopedFetchContinueLabel(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,n *ast.PContinue) (string,bool) {
    if s==nil||n==nil||!owner.ScopedTypeInfoReadyFor(generation,nil){return "",false}
    return m.scopedContinueLabel(s,generation,owner,scopedRequiredLoop(s,owner,n,n.Label))
}
func (m *nameManager) scopedFetchBreakLabel(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,n *ast.PBreak) (string,bool) {
    if s==nil||n==nil||!owner.ScopedTypeInfoReadyFor(generation,nil){return "",false}
    return m.scopedBreakLabel(s,generation,owner,scopedRequiredLoop(s,owner,n,n.Label))
}

// These top-level init names depend on the actual retained package metadata,
// not a new scope/counter or an ordinary TypeInfo attribute. programInit
// uses the source position's actual parser ToPath adapter before hashing;
// its missing start branch is the original explicit Violation.
func (m *nameManager) scopedProgramInit(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,p *ast.PProgram) (string,bool) {
    pom,ok:=scopedDesugarPositions(s,generation,owner)
    if !ok||p==nil{return "",false}
    start,found:=pom.Positions.GetStart(p)
    if !found{util.Violation("could not find the start position of "+p.String())}
    path:=pom.ToPath(start.Source).String()
    if !utf8.ValidString(path){return "",false}
    postfix:=sourcebase.NamesHash(path)
    return m.scopedTopLevelName(s,generation,owner,postfix,"$INIT")
}
func (m *nameManager) scopedTopLevelName(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,postfix,n string) (string,bool) {
    if s==nil||!owner.ScopedTypeInfoReadyFor(generation,nil){return "",false}
    pkg:=owner.PkgInfo()
    if pkg==nil||!utf8.ValidString(pkg.ID())||!utf8.ValidString(postfix)||!utf8.ValidString(n){return "",false}
    return n+"_"+pkg.ViperID()+"_"+postfix,true
}
func (m *nameManager) scopedPackageImports(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl,collector *scopedPackageInvariantCollector,p *ast.PPackage) (string,bool) {
    if s==nil||!owner.ScopedTypeInfoReadyFor(generation,nil)||collector==nil||collector.generation!=generation||
        !admittedScopedPackageProduct(p){return "",false}
    // The source caller supplies the actual imported package from its
    // retained collector's import group, not a reconstructed package id.
    retained:=false
    for _,entry:=range collector.importPreconditions{if entry.pkg==p{retained=true;break}}
    if !retained{return "",false}
    return m.scopedTopLevelName(s,generation,owner,sourcebase.NamesHash(p.Info.ID()),"$IMPORTS_FROM_FRIENDS")
}
func (m *nameManager) scopedMainFuncProofObligation(s *sourcebase.AttributeScope,generation *info.ScopedTypeInfoGenerationID,owner *implementation.TypeInfoImpl) (string,bool) {
    return m.scopedTopLevelName(s,generation,owner,"$CHECKMAIN",util.MainFuncName)
}
