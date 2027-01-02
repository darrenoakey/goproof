// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/closures/MethodObjectEncoder.scala.
//
// Translation notes:
//   - vpr is the flat Go package of the Viper port, gobra-direct/viper/silver.
//   - Scala `generatedConversions: Map[in.MethodProxy, vpr.Function]` is keyed by the case-class fields of
//     MethodProxy (name, uniqueName); conversions are emitted in generation order.
//   - Scala `vpr.FuncApp(func, args)(pos, info, errT)` takes name and result type from func.
package closures

import (
    "unicode/utf8"
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/interfaces"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// MethodObjectEncoder is the encoding of method objects.
type MethodObjectEncoder struct {
    sourceMode bool // actual selected closure diagnostic owner
	domain *ClosureDomainEncoder

	interfaces     interfaces.InterfaceComponent
	types          interfaces.TypeComponent
	poly           interfaces.PolymorphValueComponent
	interfaceUtils interfaces.InterfaceUtils

	generatedConversions map[methodProxyKey]*vpr.Function
	conversionOrder      []*vpr.Function
}

// methodProxyKey is the case-class identity of in.MethodProxy.
type methodProxyKey struct{ name, uniqueName string }

// NewMethodObjectEncoder corresponds to `class MethodObjectEncoder(domain: ClosureDomainEncoder)` with
// the Scala private vals:
//
//	private val interfaces: InterfaceComponent = new InterfaceComponentImpl
//	private val types: TypeComponent = new TypeComponentImpl
//	private val poly: PolymorphValueComponent = new PolymorphValueComponentImpl(interfaces, types)
//	private val interfaceUtils = new InterfaceUtils(interfaces, types, poly)
func NewMethodObjectEncoder(domain *ClosureDomainEncoder) *MethodObjectEncoder{return newMethodObjectEncoder(domain,false)}
func newMethodObjectEncoder(domain *ClosureDomainEncoder,sourceMode bool)*MethodObjectEncoder{
	itfs := interfaces.InterfaceComponentImpl{}
	typs := interfaces.NewTypeComponentImpl()
	poly := interfaces.NewPolymorphValueComponentImplFromComponents(itfs, typs)
	return &MethodObjectEncoder{
		domain:               domain,
        sourceMode:sourceMode,
		interfaces:           itfs,
		types:                typs,
		poly:                 poly,
		interfaceUtils:       interfaces.InterfaceUtils{Interfaces: itfs, Types: typs, Poly: poly},
		generatedConversions: map[methodProxyKey]*vpr.Function{},
	}
}

// Finalize adds every generated conversion function to the program
// (Scala `generatedConversions foreach (x => addMemberFn(x._2))`).
func (m *MethodObjectEncoder) Finalize(addMemberFn func(vpr.Member)) {
	for _, fn := range m.conversionOrder {
		addMemberFn(fn)
	}
}

// encodeMethodObject encodes method objects.
//
// [e.m] -> closureGet$[m]([e])
func (m *MethodObjectEncoder) encodeMethodObject(mo *in.MethodObject, ctx context.Context) util.CodeWriter[vpr.Exp] {
	pos, info, errT := metaOf(mo)
	return util.FlatMap(ctx.Expression(mo.Recv), func(arg vpr.Exp) util.CodeWriter[vpr.Exp] {
		fn := m.genConversion(mo.Recv.GetTyp(), mo.Meth, ctx)
		call := vpr.NewFuncApp(fn.Name(), []vpr.Exp{arg}, pos, info, fn.Typ(), errT)
		return util.Map(util.CodeErrorT(receiverNilErr(mo, call,m.sourceMode)), func(util.Unit) vpr.Exp { return call })
	})
}

// genConversion generates a function that converts expressions of type `recvType` to a closure for
// method `meth`.
//
// If recvType is not an interface type, then the following function is generated:
//
//	function closureGet$[meth](self: [recvType]): Closure
//	  requires decreases _ // the conversion always terminates
//
// Otherwise, for interface types, the following function is generated:
//
//	function closureGet$[meth](thisItf: [recvType]): Closure
//	  requires [thisItf != nil]
//	  requires decreases _ // the conversion always terminates
//	  // foreach type T that implements the interface type
//	  ensures [typeOf(thisItf) == T] ==> result == closureGet$[meth]([unbox(thisItf)])
func (m *MethodObjectEncoder) genConversion(recvType in.Type, meth *in.MethodProxy, ctx context.Context) *vpr.Function {
	key := methodProxyKey{name: meth.Name, uniqueName: meth.UniqueName}
	if fn, ok := m.generatedConversions[key]; ok {
		return fn
	}
	pos, info, errT := metaOf(meth)
	vinfo, ok := info.(*reporting.SourceVerifierInfo)
	if !ok {
		panic(rt.NewMatchError(rt.T3(pos, info, errT)))
	}

	proxy := getterFunctionProxy(meth)
	receiver := in.NewParameterIn("self", recvType, meth.GetInfo())
	// the measure is needed because the conversion is applied in pure functions and specifications whose
	// termination is checked
	terminates := vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
	vprReceiver := ctx.Variable(receiver)
	vprReceiverVar := vprReceiver.LocalVar()

	var result *vpr.Function
	switch itf := context.UnderlyingType(ctx, recvType).(type) {
	case *in.InterfaceT:
		recvNotNil := m.interfaceUtils.ReceiverNotNil(vprReceiverVar, pos, vinfo, errT, ctx)
		defTCall := func(t in.Type) vpr.Exp {
			fn := m.genConversion(t, defTMethodProxy(ctx, t, meth.Name), ctx)
			unboxed := m.poly.Unbox(m.interfaces.PolyValOf(vprReceiverVar, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos, ctx), t, pos, info, errT, ctx)
			// Scala: vpr.FuncApp(func = func, args = Seq(...))(pos, info, errT)
			return vpr.NewFuncApp(fn.Name(), []vpr.Exp{unboxed}, pos, info, fn.Typ(), errT)
		}
		valueMatchesIfTypeIs := func(t in.Type) vpr.Exp {
			lhs := vpr.NewEqCmp(
				m.interfaces.DynTypeOf(vprReceiverVar, pos, info, errT, ctx),
				m.types.TypeToExpr(t, pos, info, errT, ctx),
				pos, info, errT,
			)
			// Scala gives these three nodes no metadata
			result := vpr.NewResult(m.domain.VprType(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
			rhs := vpr.NewEqCmp(result, defTCall(t), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
			return vpr.NewImplies(lhs, rhs, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
		}
		var posts []vpr.Exp
		for _, t := range implementationsOf(ctx, itf) {
			posts = append(posts, valueMatchesIfTypeIs(t))
		}
		result = vpr.NewFunction(proxy.UniqueName, []*vpr.LocalVarDecl{ctx.Variable(receiver)}, m.domain.VprType(), []vpr.Exp{recvNotNil, terminates}, posts, rt.None[vpr.Exp](), pos, info, errT)

	default:
		result = vpr.NewFunction(proxy.UniqueName, []*vpr.LocalVarDecl{ctx.Variable(receiver)}, m.domain.VprType(), []vpr.Exp{terminates}, nil, rt.None[vpr.Exp](), pos, info, errT)
	}

	m.generatedConversions[key] = result
	m.conversionOrder = append(m.conversionOrder, result)
	return result
}

// defTMethodProxy is Scala `private def defTMethodProxy(t, name)(ctx): in.MethodProxy =
// ctx.table.lookup(t, name).get.asInstanceOf[in.MethodProxy]`.
func defTMethodProxy(ctx context.Context, t in.Type, name string) *in.MethodProxy {
	table := ctx.Table()
	p, ok := table.LookupMember(t, name)
	if !ok {
		panic(rt.NewNoSuchElementException("None.get"))
	}
	return rt.As[*in.MethodProxy](p)
}

// getterFunctionProxy is Scala
// `in.MethodProxy(s"${Names.closureGetter}$$${meth.name}", s"${Names.closureGetter}$$${meth.uniqueName}")(meth.info)`.
func getterFunctionProxy(meth *in.MethodProxy) *in.MethodProxy {
	return in.NewMethodProxy(names.ClosureGetter+"$"+meth.Name, names.ClosureGetter+"$"+meth.UniqueName, meth.GetInfo())
}

// receiverNilErr is Scala
//
//	case e@errors.PreconditionInAppFalse(_, _, _) if e causedBy call =>
//	  val info = m.vprMeta._2.asInstanceOf[Source.Verifier.Info]
//	  val recvInfo = m.recv.vprMeta._2.asInstanceOf[Source.Verifier.Info]
//	  MethodObjectGetterPreconditionError(info).dueTo(InterfaceReceiverIsNilReason(recvInfo))
func receiverNilErr(mo *in.MethodObject, call *vpr.FuncApp,sourceMode bool) reporting.ErrorTransformer {
	return func(e vpr.VerificationError) (reporting.VerificationError, bool) {
		pa, ok := e.(*vpr.PreconditionInAppFalse)
		if !ok{return nil,false}
        var caused bool
        if sourceMode{caused=reporting.ScopedSourceCausedBy(pa,call)}else{caused=reporting.CausedBy(pa,call)}
        if !caused{return nil,false}
		info := verifierInfoOf(mo)
		recvInfo := verifierInfoOf(mo.Recv)
		return reporting.NewMethodObjectGetterPreconditionError(info).DueTo(reporting.NewInterfaceReceiverIsNilReason(recvInfo)), true
	}
}

// verifierInfoOf is Scala `n.vprMeta._2.asInstanceOf[Source.Verifier.Info]`.
func verifierInfoOf(n in.Node) *reporting.SourceVerifierInfo {
	_, info, _ := metaOf(n)
	return rt.As[*reporting.SourceVerifierInfo](info)
}

// implementationsOf is Scala `ctx.table.getImplementations(recvType).toSeq`: the types implementing the
// interface, in the order of the lookup table's SortedSet. This is Map.apply, so an interface that is
// not in the table is an error, unlike with LookupTable.LookupImplementations.
func implementationsOf(ctx context.Context, itf *in.InterfaceT) []in.Type {
	table := ctx.Table()
    if implementations,selected:=table.ScopedSourceImplementations();selected{
        // MethodObjectEncoder.scala:89 uses Map.apply on the original
        // receiver type, NOT lookupImplementations (which normalizes
        // addressability and returns an empty default on absence).
        if itf==nil{panic(in.ScopedLookupTableUnavailable{Stage:"method object implementation key"})}
        types,found,known:=implementations.Get(itf)
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"method object getImplementations.apply"})}
        if !found{
            // A compact empty Map can establish absence without key
            // hashing/equality. Only now demand the actual source
            // formatted receiver for the original missing-key exception.
            if !utf8.ValidString(itf.Name){panic(in.ScopedLookupTableUnavailable{Stage:"method object missing implementation diagnostic"})}
            panic(rt.NewNoSuchElementException("key not found: "+itf.String()))
        }
        values,known:=types.Elements()
        if !known{panic(in.ScopedLookupTableUnavailable{Stage:"method object implementation SortedSet.toSeq"})}
        return values
    }
	for t, impls := range table.GetImplementations() {
		if string(t) == itf.String() {
			return impls
		}
	}
	panic(rt.NewNoSuchElementException("key not found: " + itf.String()))
}
