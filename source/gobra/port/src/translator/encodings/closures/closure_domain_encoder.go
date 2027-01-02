// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/closures/ClosureDomainEncoder.scala.
//
// Translation notes:
//   - Scala `lazy val vprType` with the side effect `domainNeeded = true` becomes VprType().
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver; metadata arguments are
//     passed explicitly where Scala uses the empty second parameter list.
//   - `specs.captVarsTypeMap` is an rt.Map (Scala key equality on vpr.Type, insertion-ordered).
package closures

import (
	"gobra-direct/translator/names"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ClosureDomainEncoder encodes the Closure domain, if needed.
type ClosureDomainEncoder struct {
	specs *ClosureSpecsEncoder

	domainNeeded bool
	// Scala lazy vals: initialise once, retry if the initializer throws.
	vprTypeMemo              rt.Lazy[*vpr.DomainType]
	nilClosureDomainFuncMemo rt.Lazy[*vpr.DomainFunc]
}

// NewClosureDomainEncoder corresponds to `class ClosureDomainEncoder(specs: ClosureSpecsEncoder)`.
func NewClosureDomainEncoder(specs *ClosureSpecsEncoder) *ClosureDomainEncoder {
	return &ClosureDomainEncoder{specs: specs}
}

// Finalize adds the Closure domain to the program iff it has been used.
func (d *ClosureDomainEncoder) Finalize(addMemberFn func(vpr.Member)) {
	if d.domainNeeded {
		addMemberFn(d.vprDomain())
	}
}

// VprType is Scala `lazy val vprType: vpr.DomainType`: using the type marks the domain as needed.
func (d *ClosureDomainEncoder) VprType() *vpr.DomainType {
	return d.vprTypeMemo.Get(func() *vpr.DomainType {
		d.domainNeeded = true
		return vpr.NewDomainType(names.ClosureDomain, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil)
	})
}

// vprDomain is the encoding of the Closure domain. It is used to represent variables with function types:
//
//	domain Closure {
//	  function closureNil(): Closure
//	  [[capturedVarsDomainFuncs]]
//	  foreach spec in the package:
//	    function closureImplements$[spec](closure: Closure, [spec.params])
//	}
//
// Domain function captVarXClosure_T is used to retrieve the X-th captured variable of T-th type,
// for closures obtained from function literals. For each type TypeT, the number of domain functions
// is the maximum number of variables with type TypeT captured by a literal within the package.
func (d *ClosureDomainEncoder) vprDomain() *vpr.Domain {
	funcs := []*vpr.DomainFunc{d.nilClosureDomainFunc()}
	funcs = append(funcs, d.capturedVarsDomainFuncs()...)
	funcs = append(funcs, d.specs.GeneratedDomainFunctions()...)
	return vpr.NewDomain(names.ClosureDomain, funcs, nil, nil, rt.None[rt.Map[string, string]](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// capturedVarsDomainFuncs assumes Types is the set of captured variables in the package.
//
// Generates, and returns in a sequence, the following domain functions:
//
//	for TypeT in Types
//	  for X=1..N(T)
//	    function captVarXClosure_[TypeT](closure: Closure): TypeT
//
// [TypeT] is the serialized name of TypeT.
func (d *ClosureDomainEncoder) capturedVarsDomainFuncs() []*vpr.DomainFunc {
	var funcs []*vpr.DomainFunc
	for _, e := range d.specs.CaptVarsTypeMap().Entries() {
		typ, num := e.F1, e.F2
		for i := 1; i <= num; i++ {
			closure := vpr.NewLocalVarDecl(names.ClosureArg, d.VprType(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
			funcs = append(funcs, closureDomainFunc(names.ClosureCaptVarDomFunc(i, typ), []vpr.AnyLocalVarDecl{closure}, typ))
		}
	}
	return funcs
}

// nilClosureDomainFunc is Scala `lazy val nilClosureDomainFunc`:
// function closureNil(): Closure
func (d *ClosureDomainEncoder) nilClosureDomainFunc() *vpr.DomainFunc {
	return d.nilClosureDomainFuncMemo.Get(func() *vpr.DomainFunc {
		return closureDomainFunc(names.ClosureNilFunc, nil, d.VprType())
	})
}

// closureDomainFunc is Scala `vpr.DomainFunc(name, args, typ)(domainName = Names.closureDomain)`, i.e.
// with the default arguments (not unique, no interpretation, no metadata).
func closureDomainFunc(name string, args []vpr.AnyLocalVarDecl, typ vpr.Type) *vpr.DomainFunc {
	return vpr.NewDomainFunc(name, args, typ, false, rt.None[string](), vpr.NoPosition, vpr.NoInfo, names.ClosureDomain, vpr.NoTrafos)
}
