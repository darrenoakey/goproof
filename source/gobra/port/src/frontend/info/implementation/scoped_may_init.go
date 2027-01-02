// Source: resolution/Enclosing.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedCodeRootScope interface {
	ast.PCodeRoot
	ast.PScope
}

type scopedMayInit struct {
	functionOrMethod *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[ast.PFunctionOrMethodDecl]]
	codeRoot *sourcebase.ScopedCachedAttribute[ast.PNode,scopedCodeRootScope]
	globalVar *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PVarDecl]]
	enclosingStruct *sourcebase.ScopedCachedAttribute[ast.PNode,sourcebase.Option[*ast.PStructType]]
}
func newScopedMayInit(d *sourcebase.Decorators[ast.PNode]) *scopedMayInit {
	t:=&scopedMayInit{}
	node:=func(n ast.PNode) *sourcebase.AttributeNode { return n.AttributeNode() }
	t.functionOrMethod=sourcebase.ScopedDownOpt(d,node,func(_ *sourcebase.AttributeScope,n ast.PNode) (ast.PFunctionOrMethodDecl,bool) {
		f,ok:=n.(ast.PFunctionOrMethodDecl); return f,ok
	})
	t.codeRoot=sourcebase.ScopedDown("enclosingCodeRoot",d,node,func(_ *sourcebase.AttributeScope,_ ast.PNode) scopedCodeRootScope {
		util.Violation("Statement does not root in a CodeRoot"); return nil
	},func(_ *sourcebase.AttributeScope,n ast.PNode) (scopedCodeRootScope,bool) {
		f,ok:=n.(scopedCodeRootScope); return f,ok
	})
	t.globalVar=sourcebase.ScopedDownOpt(d,node,func(s *sourcebase.AttributeScope,n ast.PNode) (*ast.PVarDecl,bool) {
		x,ok:=n.(*ast.PVarDecl)
		if !ok { return nil,false }
		_, global:=t.codeRoot.ApplyIn(s,x).(*ast.PPackage)
		return x,global
	})
	// Enclosing.scala:126, retained once on the same Decorators owner.
	t.enclosingStruct=sourcebase.ScopedDownOpt(d,node,func(_ *sourcebase.AttributeScope,n ast.PNode) (*ast.PStructType,bool) {
		x,ok:=n.(*ast.PStructType); return x,ok
	})
	return t
}
func (t *scopedMayInit) MayInitIn(s *sourcebase.AttributeScope,n ast.PNode) bool {
	f:=t.functionOrMethod.ApplyIn(s,n)
	local:=false
	if f.Defined {
		switch x:=f.Value.(type) {
		case *ast.PFunctionDecl: local=x.Id.Name=="init" || x.Spec.MayBeUsedInInit
		case *ast.PMethodDecl: local=x.Spec.MayBeUsedInInit
		}
	}
	// Scala evaluates both val bindings, even when the former is true.
	global:=t.globalVar.ApplyIn(s,n).Defined
	return local || global
}
