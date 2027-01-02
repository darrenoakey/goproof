// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/transform/CGEdgesTerminationTransform.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Notes:
//   - Scala compares types, proxies and members with case-class equality: in.EqualTypes, sameProxy and
//     in.StructuralEqual.
//   - Member copy semantics (Scala case-class copy): modelled by constructing new nodes with the same fields.
//   - Iteration order: table.GetMembers has the order of Scala's Map. methodsToAdd keeps insertion order,
//     as Scala's Set does up to four elements. A larger Set is ordered by the hashCode of whole members,
//     which is not reproduced: the set of generated members is identical, but the order of the appended
//     members may differ.
package transform

import (
	"fmt"
	"maps"
	"slices"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/translator/names"
	util "gobra-direct/util"
	"gobra-direct/viper/rt"
)

// cgEdgesTerminationTransform mirrors `object CGEdgesTerminationTransform extends InternalTransform`.
type cgEdgesTerminationTransform struct{}

// CGEdgesTerminationTransform generates call-graph edges from interface methods to their implementations'
// methods. This is necessary to soundly verify termination in the presence of dynamic method binding.
var CGEdgesTerminationTransform InternalTransform = cgEdgesTerminationTransform{}

// Name returns "add_cg_edges_for_termination_checking".
func (cgEdgesTerminationTransform) Name() string { return "add_cg_edges_for_termination_checking" }

// Transform is the program-to-program transformation.
func (cgEdgesTerminationTransform) Transform(p *in.Program) *in.Program {
	table := p.Table
	var methodsToRemove []in.Member
	var methodsToAdd []in.Member
	definedMethodsDelta := map[string]in.MethodLikeMember{} // by uniqueName

	addMember := func(list []in.Member, m in.Member) []in.Member {
		if indexOfMember(list, m) >= 0 {
			return list
		}
		return append(list, m)
	}

	// isEmbeddedMethod: the proxies for embedded methods defined in interface type superT are the same
	// as the method proxies for the corresponding method in an embedding interface type subT.
	isEmbeddedMethod := func(subTProxy, superTProxy *in.MethodProxy) bool {
		return sameProxy(subTProxy, superTProxy)
	}

	for typ, proxies := range table.GetMembers() {
		t, ok := typ.(*in.InterfaceT)
		if !ok {
			continue
		}
		implementations := table.LookupImplementations(t)
		for _, pr := range proxies {
			proxy, ok := pr.(*in.MethodProxy)
			if !ok {
				continue
			}
			switch m := lookupMethod(table, proxy).(type) {
			// Transforms the abstract method `m` from an interface declaration into a non-abstract method
			// containing calls to all implementations' corresponding methods (call-graph edges from the interface
			// method to its implementations). Only performed for methods with termination measures.
			case *in.Method:
				if len(m.TerminationMeasures) > 0 && !in.EqualTypes(m.Receiver.GetTyp(), t) {
					recvT := m.Receiver.GetTyp().(*in.InterfaceT)
					// Sanity check: no method is ignored by this case analysis
					util.ViolationCondition(containsType(table.LookupImplementations(recvT), t), func() string {
						return fmt.Sprintf("Method %v found for type %v even though its receiver is not %v or one of its supertypes.", m.Name, t, t)
					})
				} else if len(m.TerminationMeasures) > 0 {
					src := m.Info
					assumeFalse := in.NewAssume(in.NewExprAssertion(in.NewBoolLit(false, src), src), src)
					var optCallsToImpls []in.Stmt
					for _, subT := range implementations {
						for _, mp := range lookupByName(table, subT, proxy.Name) {
							switch implProxy := mp.(type) {
							case *in.MethodProxy:
								if _, subIsItf := subT.(*in.InterfaceT); subIsItf {
									if isEmbeddedMethod(implProxy, proxy) {
										// the contract of an embedded method is the same: no extra proof obligations
										optCallsToImpls = append(optCallsToImpls, in.NewSeqn(nil, src))
										continue
									}
									util.Violation(fmt.Sprintf("Type %v contains a re-definition of method %s. This is still not supported.", subT, proxy.Name))
								}
								implRecv, implArgs, implPres, implTerm := methodMemberParts(lookupMethod(table, implProxy))
								// Actual ordered source zip.toMap first, then receiver TypeAssertion
                                // and immutable Map.updated, then two strict map phases.
                                substs,known:=scopedCGEdgesParameterArgumentSubstitutions(implArgs,m.Args)
                                if !known{panic("source CGEdges argument substitutions unavailable")}
                                substs,known=scopedCGEdgesParameterReceiverSubstitution(substs,implRecv,in.NewTypeAssertion(m.Receiver,subT,src))
                                if !known{panic("source CGEdges receiver substitution unavailable")}
                                presToAssume:=make([]in.Assertion,len(implPres))
                                for i,pre:=range implPres{presToAssume[i]=in.ReplaceAssertion(pre,substs)}
                                assumesImplPres:=make([]in.Stmt,len(presToAssume))
                                for i,pre:=range presToAssume{assumesImplPres[i]=in.NewAssume(pre,src)}
                                annotatedSrc := annotateWithTerminationError(firstInfo(implTerm, src))
                                // Scala evaluates If's condition before constructing the
                                // then branch's result variables, receiver assertion and call.
                                cond:=in.NewEqCmp(in.NewTypeOf(m.Receiver,src),typeAsExpr(subT,src),src)
								// looking at a concrete implementation of the method
								body := append(assumesImplPres,
									// annotated so that termination errors are reported at the termination measure of the implementation
									in.NewMethodCall(parametersAsLocalVars(m.Results), in.NewTypeAssertion(m.Receiver, subT, src), implProxy, exprsOfParams(m.Args), annotatedSrc),
									assumeFalse,
									in.NewReturn(src),
								)
								optCallsToImpls = append(optCallsToImpls, in.NewIf(
									cond,
									in.NewSeqn(body, src),
									in.NewSeqn(nil, src),
									src,
								))
							default:
								util.Violation(fmt.Sprintf("Expected a MethodProxy but got %v instead.", mp))
							}
						}
					}
					stmts := append(optCallsToImpls, assumeFalse)
					newBody := in.NewBlock(nil, stmts, src)
					newMember := in.NewMethod(m.Receiver, m.Name, m.Args, m.Results, m.Pres, m.Posts, m.TerminationMeasures, nil, newBody.ToMethodBody(), src)
					methodsToRemove = addMember(methodsToRemove, m)
					methodsToAdd = addMember(methodsToAdd, newMember)
					definedMethodsDelta[proxy.UniqueName] = newMember
				}

			// Transforms the abstract pure methods from interface declarations into non-abstract pure methods:
			//   pure func (r recv) M(...)  becomes  body: call fallback on recv unless an implementation's
			//   type test on recv succeeds, in which case the implementation method is called.
			// A fallback function M_fallback with the original spec and `decreases _` is generated.
			case *in.PureMethod:
				if len(m.TerminationMeasures) > 0 && !in.EqualTypes(m.Receiver.GetTyp(), t) {
					recvT := m.Receiver.GetTyp().(*in.InterfaceT)
					// Sanity check: no method is ignored by this case analysis
					util.ViolationCondition(containsType(table.LookupImplementations(recvT), t), func() string {
						return fmt.Sprintf("Pure method %v found for type %v even though its receiver is not %v or one of its supertypes.", m.Name, t, t)
					})
				} else if len(m.TerminationMeasures) > 0 {
					util.ViolationCondition(len(m.Results) == 1, func() string { return "Expected one and only one out-parameter." })
					src := m.Info

					fallbackProxy := names.InterfaceMethodCopy(m.Name, "fallback")
					fallbackTermMeasures := []in.TerminationMeasure{in.NewNonItfMethodWildcardMeasure(in.ExprOpt{}, src)}
					fallbackFunction := in.NewPureMethod(m.Receiver, fallbackProxy, m.Args, m.Results, m.Pres, m.Posts, fallbackTermMeasures, m.BackendAnnotations, in.ExprOpt{}, m.IsOpaque, src)

					returnType := m.Results[0].GetTyp()
					fallbackProxyCall := in.NewPureMethodCall(m.Receiver, fallbackProxy, exprsOfParams(m.Args), returnType, false, src)
					var implProxies []implPair
					for _, impl := range implementations {
						for _, mp := range lookupByName(table, impl, proxy.Name) {
							implProxies = append(implProxies, implPair{impl, mp})
						}
					}
					var bodyFalseBranch in.Expr = fallbackProxyCall
					for _, ip := range implProxies {
						switch implProxy := ip.member.(type) {
						case *in.MethodProxy:
							if _, subIsItf := ip.subT.(*in.InterfaceT); !subIsItf {
								bodyFalseBranch = in.NewConditional(
									in.NewEqCmp(in.NewTypeOf(m.Receiver, src), typeAsExpr(ip.subT, src), src),
									in.NewPureMethodCall(in.NewTypeAssertion(m.Receiver, ip.subT, src), implProxy, exprsOfParams(m.Args), returnType, false, src),
									bodyFalseBranch,
									returnType,
									src,
								)
							} else if isEmbeddedMethod(implProxy, proxy) {
								// embedded method: same contract, nothing to add
								continue
							} else {
								util.Violation(fmt.Sprintf("Type %v contains a re-definition of method %s. This is still not supported.", ip.subT, proxy.Name))
							}
						default:
							util.Violation(fmt.Sprintf("Expected a MethodProxy but got %v instead.", ip.member))
						}
					}
					terminationCheckBody := in.NewConditional(in.NewBoolLit(true, src), fallbackProxyCall, bodyFalseBranch, returnType, src)
					transformedM := in.NewPureMethod(m.Receiver, m.Name, m.Args, m.Results, m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations, in.ExprOpt{Value: terminationCheckBody, Defined: true}, m.IsOpaque, src)

					methodsToRemove = addMember(methodsToRemove, m)
					methodsToAdd = addMember(methodsToAdd, transformedM)
					methodsToAdd = addMember(methodsToAdd, fallbackFunction)
					definedMethodsDelta[fallbackProxy.UniqueName] = fallbackFunction
					definedMethodsDelta[proxy.UniqueName] = transformedM
				}
			}
		}
	}

	// members = p.members minus methodsToRemove, followed by methodsToAdd
	members := slices.Clone(p.Members)
	for _, m := range methodsToRemove {
		// Seq.diff removes one occurrence per removed element
		if i := indexOfMember(members, m); i >= 0 {
			members = slices.Delete(members, i, i+1)
		}
	}
	members = append(members, methodsToAdd...)
	return in.NewProgram(p.Types, members, mergeTable(table, definedMethodsDelta), p.Info)
}

// implPair pairs an implementing type with a member proxy found for it.
type implPair struct {
	subT   in.Type
	member in.MemberProxy
}

// parameterAsLocalValVar converts a parameter into a local variable of the same name, type and info.
func parameterAsLocalValVar(id string, typ in.Type, info reporting.ParserInfo) *in.LocalVar {
	return in.NewLocalVar(id, typ, info)
}

// parametersAsLocalVars maps the out-parameters of a method to local variables (Scala `m.results map parameterAsLocalValVar`).
func parametersAsLocalVars(results []*in.ParameterOut) []*in.LocalVar {
	out := make([]*in.LocalVar, len(results))
	for i, r := range results {
		out[i] = parameterAsLocalValVar(r.Id, r.GetTyp(), r.Info)
	}
	return out
}

// exprsOfParams converts parameters to expressions (Scala parameters are expressions).
func exprsOfParams(ps []*in.ParameterIn) []in.Expr {
	out := make([]in.Expr, len(ps))
	for i, p := range ps {
		out[i] = p
	}
	return out
}

// typeAsExpr translates a Gobra type into the corresponding type expression.
func typeAsExpr(t in.Type, src reporting.ParserInfo) in.Expr {
	switch n := t.(type) {
	case *in.BoolT:
		return in.NewBoolTExpr(src)
	case *in.IntT:
		return in.NewIntTExpr(n.Kind, src)
	case *in.StringT:
		return in.NewStringTExpr(src)
	case *in.PermissionT:
		return in.NewPermTExpr(src)
	case *in.ArrayT:
		return in.NewArrayTExpr(n.Length, typeAsExpr(n.Elems, src), src)
	case *in.SliceT:
		return in.NewSliceTExpr(typeAsExpr(n.Elems, src), src)
	case *in.MapT:
		return in.NewMapTExpr(typeAsExpr(n.Keys, src), typeAsExpr(n.Values, src), src)
	case *in.SequenceT:
		return in.NewSequenceTExpr(typeAsExpr(n.T, src), src)
	case *in.SetT:
		return in.NewSetTExpr(typeAsExpr(n.T, src), src)
	case *in.MultisetT:
		return in.NewMultisetTExpr(typeAsExpr(n.T, src), src)
	case *in.MathMapT:
		return in.NewMathMapTExpr(typeAsExpr(n.Keys, src), typeAsExpr(n.Values, src), src)
	case *in.OptionT:
		return in.NewOptionTExpr(typeAsExpr(n.T, src), src)
	case *in.DefinedT:
		return in.NewDefinedTExpr(n.Name, src)
	case *in.PointerT:
		return in.NewPointerTExpr(typeAsExpr(n.T, src), src)
	case *in.TupleT:
		ts := make([]in.Expr, len(n.Ts))
		for i, e := range n.Ts {
			ts[i] = typeAsExpr(e, src)
		}
		return in.NewTupleTExpr(ts, src)
	case *in.StructT:
		fields := make([]struct {
			F0 string
			F1 in.Expr
			F2 bool
		}, n.Fields.Len())
		for i, f := range n.Fields.Values() {
			fields[i] = struct {
				F0 string
				F1 in.Expr
				F2 bool
			}{f.Name, typeAsExpr(f.Typ, src), f.Ghost}
		}
		return in.NewStructTExpr(fields, src)
	}
	util.Violation(fmt.Sprintf("no corresponding type expression matched: %v", t))
	return nil
}

// annotateWithTerminationError annotates a Single parser info with the invalid implementation termination measure annotation.
func annotateWithTerminationError(info reporting.ParserInfo) reporting.ParserInfo {
	if s, ok := info.(*reporting.ParserSingle); ok {
		return s.CreateAnnotatedInfo(&reporting.InvalidImplTermMeasureAnnotation{})
	}
	return info
}

// firstInfo returns the info of the first termination measure, or src when there is none.
func firstInfo(measures []in.TerminationMeasure, src reporting.ParserInfo) reporting.ParserInfo {
	if len(measures) > 0 {
		return measures[0].GetInfo()
	}
	return src
}

// containsType reports whether ts contains t (Scala Set.contains).
func containsType(ts []in.Type, t in.Type) bool {
	for _, x := range ts {
		if in.EqualTypes(x, t) {
			return true
		}
	}
	return false
}

// sameProxy is Scala's `==` on MethodProxy: the info is in the second parameter list and is not compared.
func sameProxy(l, r *in.MethodProxy) bool { return l.Name == r.Name && l.UniqueName == r.UniqueName }

// indexOfMember returns the index of the first element of ms that equals the method m, or -1. Members with
// different proxies are never equal, so the whole trees are compared only for equal proxies.
func indexOfMember(ms []in.Member, m in.Member) int {
	method, isMethod := m.(in.MethodLikeMember)
	return slices.IndexFunc(ms, func(x in.Member) bool {
		if x == m {
			return true
		}
		other, ok := x.(in.MethodLikeMember)
		return ok && isMethod && sameProxy(other.GetName(), method.GetName()) && in.StructuralEqual(other, method)
	})
}

// methodMemberParts extracts receiver, args, preconditions and termination measures from a method member.
func methodMemberParts(m in.MethodLikeMember) (*in.ParameterIn, []*in.ParameterIn, []in.Assertion, []in.TerminationMeasure) {
	if x, ok := m.(in.MethodMember); ok {
		return x.GetReceiver(), x.GetArgs(), x.GetPres(), x.GetTerminationMeasures()
	}
	// currently, we are not able to extract the necessary pieces of information from a BuiltInMethod
	util.Violation(fmt.Sprintf("Unexpected member %v found.", m))
	return nil, nil, nil, nil
}

// lookupMethod is `table.lookup(proxy)` for a MethodProxy, which throws for a missing key.
func lookupMethod(table *in.LookupTable, proxy *in.MethodProxy) in.MethodLikeMember {
	if m := table.LookupMethod(proxy); m != nil {
		return m
	}
	panic(rt.NewNoSuchElementException("key not found: " + rt.Str(proxy)))
}

// lookupByName is `table.lookup(t, name).toVector` (Program.scala:68: Option[MemberProxy];
// CGEdgesTerminationTransform.scala:88, 197): zero or one member proxy.
func lookupByName(table *in.LookupTable, t in.Type, name string) []in.MemberProxy {
	if m, ok := table.LookupMember(t, name); ok {
		return []in.MemberProxy{m}
	}
	return nil
}

// mergeTable is `table.merge(new in.LookupTable(definedMethods = delta))`.
func mergeTable(table *in.LookupTable, delta map[string]in.MethodLikeMember) *in.LookupTable {
	other := in.NewLookupTable()
	maps.Copy(other.DefinedMethods(), delta)
	return table.Merge(other)
}
