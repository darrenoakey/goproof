// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// NameResolution.scala:385-399 and 471-507.
package implementation

import (
    "gobra-direct/frontend"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/sourcebase"
)

type scopedClosureParamLookup struct {
    symbol sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
    pkg func(*sourcebase.AttributeScope,frontend.AbstractImport,*ast.PIdnUse) scopedLookup[st.Entity]
}

func (l scopedClosureParamLookup) TargetIn(s *sourcebase.AttributeScope,name ast.PNameOrDot) (st.ClosureSpecTarget,bool) {
    switch x:=name.(type) {
    case *ast.PNamedOperand:
        // Pinned symbTableLookup is not entity/Resolve: those may re-enter
        // the enclosing proof's parameter lookup for this very name.
        switch target:=l.symbol(s,x.Id).(type) {
        case *st.ClosureSpec: return target,true
        case *st.Closure: return target,true
        }
    case *ast.PDot:
        if base,ok:=x.Base.(*ast.PNamedOperand); ok {
            if imp,ok:=l.symbol(s,base.Id).(*st.Import); ok {
                result:=l.pkg(s,frontend.RegularImport{ImportPath:imp.Decl.ImportPath()},x.Id)
                if result.present {
                    // Only imported specs, not named literal closures.
                    if target,ok:=result.member.(*st.ClosureSpec); ok { return target,true }
                }
            }
        }
    }
    return nil,false
}

func scopedFirstNamedClosureParam(parameters []ast.PParameter,name string) (*ast.PNamedParameter,bool) {
    for _,parameter:=range parameters {
        var p *ast.PNamedParameter
        switch x:=parameter.(type) {
        case *ast.PNamedParameter:
            p=x
        case *ast.PExplicitGhostParameter:
            p,_=x.Actual.(*ast.PNamedParameter)
        }
        if p!=nil && p.Id.Name==name { return p,true }
    }
    return nil,false
}

func (l scopedClosureParamLookup) LookupIn(s *sourcebase.AttributeScope,name ast.PNameOrDot,id *ast.PIdnUse) (st.ActualVariable,bool) {
    target,ok:=l.TargetIn(s,name)
    if !ok { return nil,false }
    // Pure name resolution is deliberately permissive. Declaration/target
    // ghostness belongs to later separation, not to this scope's entity.
    if p,ok:=scopedFirstNamedClosureParam(target.Args(),id.Name); ok {
        return st.NewInParameter(p,false,false,target.Context()),true
    }
    if p,ok:=scopedFirstNamedClosureParam(target.Result().Outs.Values(),id.Name); ok {
        return st.NewOutParameter(p,true,false,target.Context()),true
    }
    return nil,false
}
