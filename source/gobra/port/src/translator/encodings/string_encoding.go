// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/StringEncoding.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// Binding notes:
//   - The super-calls guard on the overridden `typ(ctx).isDefinedAt(t)`; NewStringEncoding passes this
//     encoding as Self so that they see StringEncoding.Typ.
//   - The hooks take combinators.Context, as TypeEncoding declares them; the `ctx.X` patterns, the
//     generators and the translation of subterms use the full translator context behind it.
//   - Scala `e :: ctx.String() / m` is context.MatchString(ctx, e.GetTyp()) together with
//     e.GetTyp().GetAddressability(); in.StringT(_) and in.IntT(_, _) match the type itself.
//   - ordinary encodedStrings retains its existing rt.Map projection.
//     Selected source owner uses the actual GoString value law and Scala
//     immutable Map representation/iteration, with no dual write.
package encodings

import (
	"encoding/hex"
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

const (
	stringDomainName       = names.StringsDomain
	stringBeginning        = "stringLit"
	stringLenFuncName      = "strLen"
	stringConcatFuncName   = "strConcat"
	stringSliceName        = "strSlice"
	byteSliceToStrFuncName = "byteSliceToStrFunc"
	stringIndexFuncName    = "stringIndexFunc"
)

// StringEncoding is the leaf type encoding for Gobra's string type. Strings are encoded as Viper
// Ints (ids); literals are unique functions of the String domain, and length, concatenation,
// slicing and indexing are functions over those ids.
type StringEncoding struct {
	combinators.LeafTypeEncoding

	encodedStrings stringLiteralCache
    sourceMode bool
	isUsed         bool
	strSliceIsUsed bool

	stringTypeVal rt.Lazy[vpr.Type]
	lenFuncVal    rt.Lazy[*vpr.DomainFunc]
	concatFuncVal rt.Lazy[*vpr.DomainFunc]
	strSliceVal   rt.Lazy[*vpr.Function]

	byteSliceToStrFuncGenerator context.FunctionGenerator[util.Unit]
	stringIndexFuncGenerator    context.FunctionGenerator[util.Unit]
}

var _ combinators.LeafTypeEncoding = (*StringEncoding)(nil)

// NewStringEncoding mirrors `new StringEncoding`.
func NewStringEncoding() *StringEncoding{return newStringEncoding(false)}

// Dormant selected source literal-map and two Unit function-map owners.
func NewScopedSourceStringEncoding()*StringEncoding{return newStringEncoding(true)}

func newStringEncoding(sourceMode bool)*StringEncoding{
	e := &StringEncoding{sourceMode:sourceMode}
    if sourceMode{e.encodedStrings=newSourceStringLiteralCache()}else{e.encodedStrings=&legacyStringLiteralCache{}}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	e.byteSliceToStrFuncGenerator = newStringUnitGenerator(sourceMode,genByteSliceToStrFunc)
	e.stringIndexFuncGenerator = newStringUnitGenerator(sourceMode,genStringIndexFunc)
	return e
}

// Actual StringEncoding.scala324,391 FunctionGenerator[Unit] owners.
// Scala 2.13.18 runtime/BoxedUnit.java17,21,25–30: the sole boxed Unit
// reference is canonical, identity equality and raw hash zero.
// The native Unit projection is struct{} and has exactly one value.
func newStringUnitGenerator(sourceMode bool,gen func(util.Unit,context.Context)*vpr.Function)context.FunctionGenerator[util.Unit]{
    if !sourceMode{return context.NewFunctionGenerator(gen)}
    keys,known:=scalachamp.NewOps(
        func(util.Unit)(uint32,bool){return 0,true},
        func(util.Unit,util.Unit)(bool,bool){return true,true},
        func(util.Unit,util.Unit)(bool,bool){return true,true},
    )
    if !known{panic("source string Unit key operations unavailable")}
    return context.NewScopedSourceFunctionGenerator(keys,gen)
}

// stringContext recovers the complete translator context from the subset that TypeEncoding methods
// take. The translator only ever passes a context.Context; anything else is a violation.
func stringContext(c combinators.Context) context.Context {
	ctx, ok := c.(context.Context)
	if !ok {
		gobrautil.Violation("string encoding applied to an incomplete translator context")
	}
	return ctx
}

// stringMeta is Scala `val (pos, info, errT) = n.vprMeta`.
func stringMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	m := in.Meta(n)
	return m.Position, m.Info, m.ErrorTrafo
}

// genLitFuncName is stringBeginning followed by the lower-case hex encoding of the literal's bytes.
func genLitFuncName(lit gobrautil.GoString) string {
	return stringBeginning + hex.EncodeToString(lit.Bytes())
}

// Typ translates a type into a Viper type: Int for exclusive strings, Ref for shared ones.
func (e *StringEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	ctx := stringContext(leafCtx)
	isDefinedAt := func(x in.Type) bool {
		x, m := context.MatchAddressability(x)
		switch {
		case context.MatchString(ctx, x) && m == theory.Exclusive:
			return true
		case context.MatchString(ctx, x) && m == theory.Shared:
			return true
		}
		return false
	}
	apply := func(x in.Type) vpr.Type {
		x, m := context.MatchAddressability(x)
		switch {
		case context.MatchString(ctx, x) && m == theory.Exclusive:
			return e.stringType()
		case context.MatchString(ctx, x) && m == theory.Shared:
			return vpr.Ref
		}
		panic(rt.NewMatchError(x))
	}
	return util.NewPartialFunction(isDefinedAt, apply)
}

// stringType is the Viper type of string values. Evaluating it records that strings are used.
func (e *StringEncoding) stringType() vpr.Type {
	return e.stringTypeVal.Get(func() vpr.Type {
		e.isUsed = true
		return vpr.Int
	})
}

// isByteT is the Scala pattern `in.IntT(_, TypeBounds.Byte)`.
func isByteT(t in.Type) bool {
	i, ok := t.(*in.IntT)
	return ok && gobrautil.EqualIntegerKinds(i.Kind, gobrautil.Byte)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
//	[ strLit: string° ] -> stringLitX() where X is a unique suffix dependant on the value of the string literal
//	[ len(s: string) ] -> strLen([s])
//	[ (s1: string) + (s2: string) ] -> strConcat([ s1 ], [ s2 ])
//	[ s[low : high] : string -> strSlice([ s ], [ low ], [ high ])
//	[ string(s :: []byte) ] -> byteSliceToStrFunc([ s ])
func (e *StringEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	type expWriter = util.CodeWriter[vpr.Exp]

	ctx := stringContext(leafCtx)
	isString := func(x in.Expr) bool {
		_, typ := context.MatchTyped(x)
		return context.MatchString(ctx, typ)
	}

	return rt.OrElse(func(x in.Expr) (expWriter, bool) {
		// Both leading source cases have the outer :: extractor. It forces
		// typ before the nested concrete expression pattern, on each case.
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.DfltVal); ok {
				typ, mode := context.MatchAddressability(typ)
				if context.MatchString(ctx, typ) && mode == theory.Exclusive {
					// the empty string is the default string value
					return util.UnitWriter[util.CodeKind](stringDomainApp(e.makeFunc(gobrautil.EmptyGoString()), n)), true
				}
			}
		}
		{
			exp, typ := context.MatchTyped(x)
			if n, ok := exp.(*in.StringLit); ok {
				_, mode := context.MatchAddressability(typ)
				if mode == theory.Exclusive {
					return util.UnitWriter[util.CodeKind](stringDomainApp(e.makeFunc(n.S), n)), true
				}
			}
		}

		switch n := x.(type) {
		case *in.Length:
			if isString(n.Exp) {
				return util.Map(ctx.Expression(n.Exp), func(vE vpr.Exp) vpr.Exp {
					return stringDomainApp(e.lenFunc(), n, vE)
				}), true
			}

		case *in.Add:
			if isString(n.Left) && isString(n.Right) {
				return util.FlatMap(ctx.Expression(n.Left), func(lEncoded vpr.Exp) expWriter {
					return util.Map(ctx.Expression(n.Right), func(rEncoded vpr.Exp) vpr.Exp {
						return stringDomainApp(e.concatFunc(), n, lEncoded, rEncoded)
					})
				}), true
			}

		case *in.Slice:
			if isString(n.Base) {
				return util.FlatMap(ctx.Expression(n.Base), func(baseExp vpr.Exp) expWriter {
					return util.FlatMap(ctx.Expression(n.Low), func(lowExp vpr.Exp) expWriter {
						return util.Map(ctx.Expression(n.High), func(highExp vpr.Exp) vpr.Exp {
							fn := e.strSlice()
							return combinators.WithSrc(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
								return vpr.FuncAppObj.Apply(fn, []vpr.Exp{baseExp, lowExp, highExp}, pos, info, errT)
							}, n)
						})
					})
				}), true
			}

		case *in.Conversion:
			if _, ok := n.NewType.(*in.StringT); !ok {
				break
			}
			_, typ := context.MatchTyped(n.Expr)
			if elem, ok := context.MatchSlice(ctx, typ); ok && isByteT(elem) {
				pos, info, errT := stringMeta(n)
				return util.Map(ctx.Expression(n.Expr), func(vE vpr.Exp) vpr.Exp {
					return e.byteSliceToStrFuncGenerator.Apply([]vpr.Exp{vE}, util.Unit{})(pos, info, errT)(ctx)
				}), true
			}

		case *in.IndexedExp:
			if _, ok := n.BaseUnderlyingType.(*in.StringT); ok {
				pos, info, errT := stringMeta(n)
				return util.FlatMap(ctx.Expression(n.Base), func(baseExp vpr.Exp) expWriter {
					return util.Map(ctx.Expression(n.Index), func(indexExp vpr.Exp) vpr.Exp {
						return e.stringIndexFuncGenerator.Apply([]vpr.Exp{baseExp, indexExp}, util.Unit{})(pos, info, errT)(ctx)
					})
				}), true
			}
		}
		return expWriter{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// Statement encodes the (effectful) conversion from a string to a []byte
//
//	[ target = []byte(str) ] ->
//	  [
//	    var s []byte
//	    inhale forall i Int :: { &s[i] } 0 <= i && i < len(s) ==> acc(&s[i])
//	    inhale len(s) == len(str) // (*)
//	    inhale forall i Int :: { &s[i] }{ str[i] } 0 <= i && i < len(s) ==> str[i] == s[i]
//	    target = s
//	  ]
//
// Note that (*) is correct because the len() function returns the number of bytes in a string.
func (e *StringEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	type stmtWriter = util.CodeWriter[vpr.Stmt]

	ctx := stringContext(leafCtx)
	return rt.OrElse(func(x in.Stmt) (stmtWriter, bool) {
		conv, ok := x.(*in.EffectfulConversion)
		if !ok {
			return stmtWriter{}, false
		}
		newType, ok := conv.NewType.(*in.SliceT)
		if !ok || !isByteT(newType.Elems) {
			return stmtWriter{}, false
		}
		_, exprType := context.MatchTyped(conv.Expr)
		if !context.MatchString(ctx, exprType) {
			return stmtWriter{}, false
		}
		// the argument of type string is not used in the viper encoding. May change in the future to be able to prove more
		// interesting properties
		pos, info, errT := stringMeta(conv)
		convInfo := conv.GetInfo()

		sliceT := byteSliceT()
		name, ok := ctx.FreshNames().Next()
		if !ok {
			gobrautil.Violation("fresh name iterator exhausted")
		}
		slice := in.NewLocalVar(name, sliceT, convInfo)
		vprSlice := ctx.Variable(slice)
		qtfVar := in.NewBoundVar("i", in.NewIntT(theory.BoundVariable, gobrautil.UnboundedInteger), convInfo)
		post1 := byteSliceAccess(slice, qtfVar, sliceT, in.NewFullPerm(convInfo), convInfo)
		post2 := sameLength(slice, conv.Expr, convInfo)
		post3 := sameBytes(slice, conv.Expr, qtfVar, sliceT, convInfo)

		// inhale is Scala `vprPost <- goA(post); _ <- write(vpr.Inhale(vprPost)(pos, info, errT))`, followed by next.
		inhale := func(post in.Assertion, next func() stmtWriter) stmtWriter {
			return util.FlatMap(ctx.Assertion(post), func(vprPost vpr.Exp) stmtWriter {
				return util.FlatMap(util.CodeWrite(vpr.NewInhale(vprPost, pos, info, errT)), func(util.Unit) stmtWriter { return next() })
			})
		}
		return util.CodeSeqn(util.FlatMap(util.CodeLocal(vprSlice), func(util.Unit) stmtWriter {
			return inhale(post1, func() stmtWriter {
				return inhale(post2, func() stmtWriter {
					return inhale(post3, func() stmtWriter {
						return ctx.Assignment(in.NewAssigneeVar(conv.Target), slice, conv)
					})
				})
			})
		})), true
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

// byteSliceT is the type []byte of the variables that the string conversions introduce.
func byteSliceT() *in.SliceT {
	return in.NewSliceT(in.NewIntT(theory.SliceElement, gobrautil.Byte), theory.OutParameter)
}

// indexInRange returns: 0 <= i && i < len(s).
func indexInRange(i, s in.Expr, info reporting.ParserInfo) in.Expr {
	zero := in.NewIntLit(big.NewInt(0), gobrautil.UnboundedInteger, gobrautil.Decimal, info)
	return in.NewAnd(in.NewAtMostCmp(zero, i, info), in.NewLessCmp(i, in.NewLength(s, info), info), info)
}

// byteSliceTrigger returns the trigger { &s[i] }.
func byteSliceTrigger(s, i in.Expr, sliceT *in.SliceT, info reporting.ParserInfo) *in.Trigger {
	return in.NewTrigger([]in.TriggerExpr{in.RefOf(in.NewIndexedExp(s, i, sliceT, info), info)}, info)
}

// byteSliceAccess returns: forall i Int :: { &s[i] } 0 <= i && i < len(s) ==> acc(&s[i], perm).
func byteSliceAccess(s in.Expr, i *in.BoundVar, sliceT *in.SliceT, perm in.Expr, info reporting.ParserInfo) in.Assertion {
	return in.NewSepForall(
		[]*in.BoundVar{i},
		[]*in.Trigger{byteSliceTrigger(s, i, sliceT, info)},
		in.NewImplication(
			indexInRange(i, s, info),
			in.NewAccess(in.NewAccessibleAddress(in.NewIndexedExp(s, i, sliceT, info)), perm, info),
			info,
		),
		info,
	)
}

// sameLength returns: len(s) == len(str).
func sameLength(s, str in.Expr, info reporting.ParserInfo) in.Assertion {
	return in.NewExprAssertion(in.NewEqCmp(in.NewLength(s, info), in.NewLength(str, info), info), info)
}

// sameBytes returns: forall i Int :: { &s[i] }{ str[i] } 0 <= i && i < len(s) ==> str[i] == s[i].
func sameBytes(s, str in.Expr, i *in.BoundVar, sliceT *in.SliceT, info reporting.ParserInfo) in.Assertion {
	strAt := func() *in.IndexedExp { return in.NewIndexedExp(str, i, in.NewStringT(theory.Exclusive), info) }
	return in.NewSepForall(
		[]*in.BoundVar{i},
		[]*in.Trigger{
			byteSliceTrigger(s, i, sliceT, info),
			in.NewTrigger([]in.TriggerExpr{strAt()}, info),
		},
		in.NewImplication(
			indexInRange(i, s, info),
			in.NewExprAssertion(in.NewEqCmp(strAt(), in.NewIndexedExp(s, i, sliceT, info), info), info),
			info,
		),
		info,
	)
}

// Finalize adds the string domain and the used helper functions if strings are used.
func (e *StringEncoding) Finalize(addMemberFn func(vpr.Member)) {
	if e.isUsed {
		addMemberFn(e.genDomain())
		if e.strSliceIsUsed {
			addMemberFn(e.strSlice())
		}
		e.byteSliceToStrFuncGenerator.Finalize(addMemberFn)
		e.stringIndexFuncGenerator.Finalize(addMemberFn)
	}
}

// stringDomainApp is Scala `withSrc(vpr.DomainFuncApp(func, args, Map.empty), src)`.
func stringDomainApp(fn *vpr.DomainFunc, src in.Node, args ...vpr.Exp) vpr.Exp {
	pos, info, errT := stringMeta(src)
	return vpr.DomainFuncAppObj.Apply(fn, args, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), pos, info, errT)
}

// stringDomainAppNoSrc is Scala `vpr.DomainFuncApp(func, args, Map.empty)()`.
func stringDomainAppNoSrc(fn *vpr.DomainFunc, args ...vpr.Exp) vpr.Exp {
	return vpr.DomainFuncAppObj.Apply(fn, args, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// newStringDomainFunc is Scala `vpr.DomainFunc(name, formalArgs, typ, unique)(domainName = domainName)`.
func newStringDomainFunc(name string, formalArgs []vpr.AnyLocalVarDecl, typ vpr.Type, unique bool) *vpr.DomainFunc {
	return vpr.NewDomainFunc(name, formalArgs, typ, unique, rt.None[string](), vpr.NoPosition, vpr.NoInfo, stringDomainName, vpr.NoTrafos)
}

// newStringAxiom is Scala `vpr.AnonymousDomainAxiom(exp)(domainName = domainName)`.
func newStringAxiom(exp vpr.Exp) vpr.DomainAxiom {
	return vpr.NewAnonymousDomainAxiom(exp, vpr.NoPosition, vpr.NoInfo, stringDomainName, vpr.NoTrafos)
}

func newStringVarDecl(name string, typ vpr.Type) *vpr.LocalVarDecl {
	return vpr.NewLocalVarDecl(name, typ, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// makeFunc encodes every string literal in the program as a unique domain function in the String
// domain, whose value corresponds to the string id.
//
//	unique function stringLitX(): Int
//
// Here, X is a unique suffix depending on the literal value.
func (e *StringEncoding) makeFunc(name gobrautil.GoString) *vpr.DomainFunc {
	if fn, ok := e.encodedStrings.get(name); ok {
		return fn
	}
	fn := newStringDomainFunc(genLitFuncName(name), nil, e.stringType(), true)
	e.encodedStrings.put(name,fn)
	return fn
}

// lenFunc generates
//
//	function strLen(id: Int): Int
func (e *StringEncoding) lenFunc() *vpr.DomainFunc {
	return e.lenFuncVal.Get(func() *vpr.DomainFunc {
		return newStringDomainFunc(stringLenFuncName, []vpr.AnyLocalVarDecl{newStringVarDecl("id", e.stringType())}, vpr.Int, false)
	})
}

// concatFunc generates
//
//	function strConcat(l: Int, r: Int): Int
//
// where l and r are string ids
func (e *StringEncoding) concatFunc() *vpr.DomainFunc {
	return e.concatFuncVal.Get(func() *vpr.DomainFunc {
		formalArgs := []vpr.AnyLocalVarDecl{newStringVarDecl("l", e.stringType()), newStringVarDecl("r", e.stringType())}
		return newStringDomainFunc(stringConcatFuncName, formalArgs, e.stringType(), false)
	})
}

// strSlice generates
//
//	function strSlice(s: Int, l: Int, h: Int): Int
//	  requires 0 <= l
//	  requires l <= h
//	  requires h <= len(s)
//	  ensures strLen(s) == h - l
//	  decreases _
//
// where s is a string id and l and r are the lower and upper bounds of the slice
func (e *StringEncoding) strSlice() *vpr.Function {
	return e.strSliceVal.Get(func() *vpr.Function {
		e.strSliceIsUsed = true
		argS := newStringVarDecl("s", e.stringType())
		argL := newStringVarDecl("l", vpr.Int)
		argH := newStringVarDecl("h", vpr.Int)
		leCmp := func(l, r vpr.Exp) vpr.Exp { return vpr.NewLeCmp(l, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) }
		return vpr.NewFunction(
			stringSliceName,
			[]*vpr.LocalVarDecl{argS, argL, argH},
			e.stringType(),
			[]vpr.Exp{
				leCmp(vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos), argL.LocalVar()),
				leCmp(argL.LocalVar(), argH.LocalVar()),
				leCmp(argH.LocalVar(), stringDomainAppNoSrc(e.lenFunc(), argS.LocalVar())),
				util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
					return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
				}, "This function is assumed to terminate"),
			},
			[]vpr.Exp{
				vpr.NewEqCmp(
					stringDomainAppNoSrc(e.lenFunc(), vpr.NewResult(e.stringType(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)),
					vpr.NewSub(argH.LocalVar(), argL.LocalVar(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
					vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
				),
			},
			rt.None[vpr.Exp](),
			vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
		)
	})
}

// genDomain generates the String domain.
func (e *StringEncoding) genDomain() *vpr.Domain {
	eqCmp := func(l, r vpr.Exp) vpr.Exp { return vpr.NewEqCmp(l, r, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos) }
	literals := e.encodedStrings.entries()

	// The length of every string literal in the program is axiomatized as
	//   axiom {
	//     strLen(literal()) == X
	//   }
	// where `literal` is one of the generated unique domain functions and X is the length of the corresponding string
	litLenAxioms := make([]vpr.DomainAxiom, len(literals))
	for i, lit := range literals {
        function:=lit.F2
        if e.sourceMode{
            // Original keys.toSeq.map performs a fresh Map.apply for
            // each key after capturing the immutable key sequence.
            var found bool
            function,found=e.encodedStrings.get(lit.F1)
            if !found{panic("source encoded string Map.apply binding unavailable")}
        }
		encodedStr := stringDomainAppNoSrc(function)
		lenCall := stringDomainAppNoSrc(e.lenFunc(), encodedStr)
		litLenAxioms[i] = newStringAxiom(eqCmp(lenCall, vpr.NewIntLit(lit.F1.Length(), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)))
	}

	// Every string has a non-negative length:
	//   axiom {
	//     forall x string :: { strLen(str) } 0 <= strLen(x)
	//   }
	qtfVar := newStringVarDecl("str", e.stringType())
	lenApp := stringDomainAppNoSrc(e.lenFunc(), qtfVar.LocalVar())
	lenTrigger := vpr.NewTrigger([]vpr.Exp{lenApp}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	zero := vpr.NewIntLit(big.NewInt(0), vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	lenAxiom := newStringAxiom(vpr.NewForall(
		[]*vpr.LocalVarDecl{qtfVar},
		[]*vpr.Trigger{lenTrigger},
		vpr.NewLeCmp(zero, lenApp, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	))

	// Generates
	//   axiom {
	//     forall l: Int, r: Int :: {strLen(strConcat(l, r))} strLen(strConcat(l, r)) == strLen(l) + strLen(r)
	//   }
	//   where l and r correspond to string ids
	var1 := newStringVarDecl("l", e.stringType())
	var2 := newStringVarDecl("r", e.stringType())
	lenConcat := stringDomainAppNoSrc(e.lenFunc(), stringDomainAppNoSrc(e.concatFunc(), var1.LocalVar(), var2.LocalVar()))
	appTrigger := vpr.NewTrigger([]vpr.Exp{lenConcat}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
	lenSum := vpr.NewAdd(
		stringDomainAppNoSrc(e.lenFunc(), var1.LocalVar()),
		stringDomainAppNoSrc(e.lenFunc(), var2.LocalVar()),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
	appAxiom := newStringAxiom(vpr.NewForall(
		[]*vpr.LocalVarDecl{var1, var2},
		[]*vpr.Trigger{appTrigger},
		eqCmp(lenConcat, lenSum),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	))

	functions := []*vpr.DomainFunc{e.lenFunc(), e.concatFunc()}
    if e.sourceMode{
        // Original values.toSeq is separately demanded at the final
        // Domain argument, not reused from the earlier key snapshot.
        literals=e.encodedStrings.entries()
    }
	for _, lit := range literals {
		functions = append(functions, lit.F2)
	}
	return vpr.NewDomain(
		stringDomainName,
		functions,
		append([]vpr.DomainAxiom{appAxiom, lenAxiom}, litLenAxioms...),
		nil,
		rt.None[rt.Map[string, string]](),
		vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos,
	)
}

// genPureStringFunc translates a bodyless pure function that is assumed to terminate.
func genPureStringFunc(name string, args []*in.ParameterIn, res *in.ParameterOut, pre in.Assertion, posts []in.Assertion, ctx context.Context) *vpr.Function {
	info := reporting.ParserInternalSingleton
	fn := in.NewPureFunction(
		in.NewFunctionProxy(name, info),
		args,
		[]*in.ParameterOut{res},
		[]in.Assertion{pre},
		posts,
		[]in.TerminationMeasure{in.NewNonItfMethodWildcardMeasure(in.ExprOpt{}, info)},
		nil,
		in.ExprOpt{},
		false,
		info,
	)
	return ctx.Function(fn).Res
}

// genByteSliceToStrFunc generates the function
//
//	requires forall i int :: { &s[i] } 0 <= i && i < len(s) ==> acc(&s[i], _)
//	ensures  len(s) == len(res) // (*)
//	ensures  forall i int :: { res[i] }{ &s[i] } 0 <= i && i < len(s) ==> res[i] == s[i]
//	decreases _
//	pure func byteSliceToStrFunc(s []byte) (res string)
//
// Note that (*) is correct because the function len() returns the number of bytes in a string.
func genByteSliceToStrFunc(_ util.Unit, ctx context.Context) *vpr.Function {
	info := reporting.ParserInternalSingleton
	paramT := byteSliceT()
	param := in.NewParameterIn("s", paramT, info)
	res := in.NewParameterOut("res", in.NewStringT(theory.OutParameter), info)
	qtfVar := in.NewBoundVar("i", in.NewIntT(theory.BoundVariable, gobrautil.UnboundedInteger), info)
	pre := byteSliceAccess(param, qtfVar, paramT, in.NewWildcardPerm(info), info)
	post1 := sameLength(param, res, info)
	post2 := sameBytes(param, res, qtfVar, paramT, info)
	return genPureStringFunc(byteSliceToStrFuncName, []*in.ParameterIn{param}, res, pre, []in.Assertion{post1, post2}, ctx)
}

// genStringIndexFunc generates the function
//
//	requires 0 <= i && i < len(s)
//	decreases _
//	pure func stringIndexFunc(s string, i int) (res byte)
func genStringIndexFunc(_ util.Unit, ctx context.Context) *vpr.Function {
	info := reporting.ParserInternalSingleton
	param1 := in.NewParameterIn("s", in.NewStringT(theory.Exclusive), info)
	param2 := in.NewParameterIn("i", in.NewIntT(theory.Exclusive, gobrautil.DefaultInt), info)
	res := in.NewParameterOut("res", in.NewIntT(theory.Exclusive, gobrautil.Byte), info)
	pre := in.NewExprAssertion(indexInRange(param2, param1, info), info)
	return genPureStringFunc(stringIndexFuncName, []*in.ParameterIn{param1, param2}, res, pre, nil, ctx)
}
