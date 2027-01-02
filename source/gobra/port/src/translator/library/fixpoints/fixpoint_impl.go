// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/fixpoints/FixpointImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Global constants are resolved through the internal AST; metadata uses flat Silver.
package fixpoints

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"fmt"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// One immutable cell of the actual _generatedDomains Scala List.
type fixpointDomainCons struct{
    head *vpr.Domain
    tail *fixpointDomainCons
}

// FixpointImpl mirrors class FixpointImpl extends Fixpoint.
type FixpointImpl struct {
	// generatedDomains is kept newest first, matching Scala's `_generatedDomains ::= domain` prepend.
	generatedDomains *fixpointDomainCons
}

// NewFixpointImpl constructs a FixpointImpl with no generated domains.
func NewFixpointImpl() *FixpointImpl {
	return &FixpointImpl{}
}

// Finalize emits every generated domain to addMemberFn, in list order.
func (f *FixpointImpl) Finalize(addMemberFn func(vpr.Member)) {
	for cell:=f.generatedDomains;cell!=nil;cell=cell.tail {
		addMemberFn(cell.head)
	}
}

// GeneratedDomains returns the newest-first list of generated constant domains.
func (f *FixpointImpl) GeneratedDomains() []*vpr.Domain {
    // Read-only native projection of the immutable source list.
    var out []*vpr.Domain
    for cell:=f.generatedDomains;cell!=nil;cell=cell.tail{out=append(out,cell.head)}
    return out
}

// Create generates the domain holding the constant get function and its defining axiom.
func (f *FixpointImpl) Create(gc *in.GlobalConstDecl, ctx Context) {
	domainName := constantDomainName(gc.Left)
	pos, info, errT := vprMeta(gc)

	getFunc := constantGetDomainFunc(gc.Left, ctx)
	getFuncApp := f.Get(gc.Left, ctx)
	getAxiom := vpr.NewNamedDomainAxiom(
		fmt.Sprintf("get_constant%s", gc.Left.Id_()),
		vpr.NewEqCmp(getFuncApp, ctx.Expression(gc.Right).Res, pos, info, errT),
		vpr.NoPosition, vpr.NoInfo, domainName, vpr.NoTrafos,
	)

    var domain *vpr.Domain
    if sourceFixpointContext(ctx){
        fs:=sourcewriterlist.Literal[*vpr.DomainFunc](getFunc)
        axs:=sourcewriterlist.Literal[vpr.DomainAxiom](getAxiom)
        tv:=sourcewriterlist.Nil[*vpr.TypeVar]()
        var known bool
        domain,known=vpr.NewScopedSourceListDomain(domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source fixpoint Domain"})}
    }else{
        domain=vpr.NewDomain(domainName,[]*vpr.DomainFunc{getFunc},[]vpr.DomainAxiom{getAxiom},nil,rt.None[rt.Map[string,string]](),vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
    }
	f.generatedDomains = &fixpointDomainCons{head:domain,tail:f.generatedDomains}
}

// Get is a function application of the constant's get domain function, with no arguments.
func (f *FixpointImpl) Get(gc in.GlobalConst, ctx Context) *vpr.DomainFuncApp {
	pos, info, errT := vprMeta(gc)
	return vpr.DomainFuncAppObj.Apply(constantGetDomainFunc(gc, ctx), nil, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// constantGetDomainFunc declares the nullary domain function `constant_<id>` of the constant's type.
func constantGetDomainFunc(gc in.GlobalConst, ctx Context) *vpr.DomainFunc {
	v, ok := gc.(*in.GlobalConstVal)
	if !ok {
		// Scala: `case _ => ???`
		panic(rt.NewNotImplementedError("scala.Predef.??? : constant get function for a non-value global constant"))
	}
	pos, info, errT := vprMeta(gc)
    if sourceFixpointContext(ctx){
        name:=fmt.Sprintf("constant_%s",v.Id)
        typ:=ctx.Typ(v.GetTyp())
        f,known:=vpr.NewScopedSourceDefaultDomainFunc(name,typ,pos,info,constantDomainName(v),errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source constant get DomainFunc"})}
        return f
    }
	return vpr.NewDomainFunc(
		fmt.Sprintf("constant_%s", v.Id),
		nil,
		ctx.Typ(v.GetTyp()),
		false, rt.None[string](), pos, info, constantDomainName(v), errT,
	)
}

// constantDomainName is the Scala `Constant<id>` domain name.
func constantDomainName(c in.GlobalConst) string {
	return fmt.Sprintf("Constant%s", c.Id_())
}

// vprMeta extracts the Viper position, info and error trafo of a node (Scala `node.vprMeta`).
func vprMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

func sourceFixpointContext(ctx Context)bool{
    x,ok:=ctx.(interface{ScopedSourceWriterCausedBy()bool})
    return ok&&x.ScopedSourceWriterCausedBy()
}
