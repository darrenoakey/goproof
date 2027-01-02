// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/encodings/adts/AdtEncoding.scala.
//
// Source-only translation. Encoder hooks use the combinator context; ADT
// extraction and match translation need the full context's type lookup.
package adts

import (
	"fmt"
	"math/big"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/translator/context"
	"gobra-direct/translator/encodings/combinators"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// AdtEncoding is the Go port of the Scala class AdtEncoding extends LeafTypeEncoding.
type AdtEncoding struct {
	combinators.LeafTypeEncoding
    sourceMode bool // selected actual default source ADT encoding
}

var _ combinators.LeafTypeEncoding = (*AdtEncoding)(nil)

// NewAdtEncoding constructs the encoding.
func NewAdtEncoding() *AdtEncoding{return newAdtEncoding(false)}
func NewScopedSourceAdtEncoding()*AdtEncoding{return newAdtEncoding(true)}
func newAdtEncoding(sourceMode bool)*AdtEncoding{
	e := &AdtEncoding{sourceMode:sourceMode}
	e.LeafTypeEncoding = &combinators.LeafTypeEncodingImpl{TypeEncodingImpl: combinators.TypeEncodingImpl{Self: e}}
	return e
}

func adtMeta(n in.Node) (vpr.Position, vpr.Info, vpr.ErrorTrafo) {
	meta := in.Meta(n)
	return meta.Position, meta.Info, meta.ErrorTrafo
}

// Typ translates a type into a Viper type. It is the Go port of override def typ(ctx).
func (e *AdtEncoding) Typ(leafCtx combinators.Context) util.PartialFunction[in.Type, vpr.Type] {
	return util.NewPartialFunction(
		func(t in.Type) bool {
			ctx := any(leafCtx).(context.Context)
			t, _ = context.MatchAddressability(t)
			if _, ok := context.MatchAdt(ctx, t); ok {
				return true
			}
			_, ok := context.MatchAdtClause(ctx, t)
			return ok
		},
		func(t in.Type) vpr.Type {
			ctx := any(leafCtx).(context.Context)
			t, m := context.MatchAddressability(t)
			if a, ok := context.MatchAdt(ctx, t); ok {
				if m == theory.Exclusive {
					return adtType(a.Name)
				}
				return vpr.Ref
			}
			if ct, ok := context.MatchAdtClause(ctx, t); ok {
				if m == theory.Exclusive {
					return adtType(ct.AdtT.Name)
				}
				return vpr.Ref
			}
			panic(rt.NewMatchError(t))
		},
	)
}

// adtType is the Go port of private def adtType(adtName) = vpr.DomainType(adtName, Map.empty)(Seq.empty).
func adtType(adtName string) *vpr.DomainType {
	return vpr.NewDomainType(adtName, rt.EmptyMap[*vpr.TypeVar, vpr.Type](), nil)
}

// Member is the Go port of override def member(ctx): in.Member ==> MemberWriter[Vector[vpr.Member]].
//
// [type X adt{ clause1{F11, ...}; ...; clauseN{FN1, ...} }] ->
//
//	domain X {
//
//	  // constructors
//	  X_clause1(Type(F11), ...): X
//	  ...
//
//	  // destructors
//	  X_F11(X): Type(F11)
//	  ...
//
//	  // default
//	  X_default(): X
//
//	  // tags
//	  X_tag(X): Int
//	  unique X_clause1_tag(): Int
//	  ...
//
//	  // rank function
//	  rank(): Int
//
//	  axiom {
//	    forall f11: F11, ... :: { X_clause1(f11, ...) }
//	      X_tag(X_clause1(f11, ...)) == X_clause1_tag() && X_F11(X_clause1(f11, ...)) )) == f11 && ...
//	    ...
//	  }
//
//	  axiom {
//	    forall t: X :: {X_clause1_f11(t)}...{X_clause1_f1N(t)}
//	      X_tag(t) == X_clause1_tag() ==> t == X_clause1(X_clause1_f11(t), ...)
//	    ...
//	  }
//
//	  axiom {
//	    forall t: X :: {X_tag(t)} t == X_clause1(X_clause1_f11(t), ...) || t == ...
//	  }
//
//	  axiom {
//	    forall t X :: {rank(t)} 0 <= rank(t)
//	  }
//
//	  // for every parameter pi of a constructor C with arity n, if pi has an ADT type:
//	  axiom {
//	    forall p1, ..., pn ==> rank(pi) < rank(C(p1, ..., pi, ..., pn))
//	  }
//	  ...
//
//	}
func (e *AdtEncoding) Member(leafCtx combinators.Context) rt.PF[in.Member, util.MemberWriter[[]vpr.Member]] {
	return func(m in.Member) (util.MemberWriter[[]vpr.Member], bool) {
		adt, ok := m.(*in.AdtDefinition)
		if !ok {
			return util.MemberWriter[[]vpr.Member]{}, false
		}
		ctx := any(leafCtx).(context.Context)
		aPos, aInfo, aErrT := adtMeta(adt)
		adtName := adt.Name // X
		adtT := adtType(adtName)

		adtDecl := func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.LocalVarDecl {
			return vpr.NewLocalVarDecl("t", adtT, pos, info, errT)
		}

        if util.ScopedSourceMemberWriterContext(ctx){
            sourcePrefix:=sourceAdtFunctions(adt,leafCtx,adtName,adtT,adtDecl,aPos,aInfo,aErrT)
            return sourceAdtAxiomsAndDomain(adt,sourcePrefix,leafCtx,ctx,adtName,adtT,adtDecl,aPos,aInfo,aErrT),true
        }
		fieldDecls := func(clause *in.AdtClause) []*vpr.LocalVarDecl {
			cPos, cInfo, cErrT := adtMeta(clause)
			return rt.Map1(clause.Args, func(field *in.Field) *vpr.LocalVarDecl {
				return vpr.NewLocalVarDecl(field.Name, leafCtx.Typ(field.Typ), cPos, cInfo, cErrT)
			})
		}

        var constructors,destructors,clauseTags []*vpr.DomainFunc
        var defaultFunc,tagFunc *vpr.DomainFunc
		// constructors
		constructors = rt.Map1(adt.Clauses, func(clause *in.AdtClause) *vpr.DomainFunc {
			cPos, cInfo, cErrT := adtMeta(clause)
			return vpr.NewDomainFunc(
				names.ConstructorAdtName(adtName, clause.Name.GetName()),
				rt.Up[vpr.AnyLocalVarDecl](fieldDecls(clause)),
				adtT,
				false,
				rt.None[string](),
				cPos, cInfo, adtName, cErrT,
			)
		})

		// destructors
		for _, clause := range adt.Clauses {
			for _, field := range clause.Args {
				fieldPos, fieldInfo, fieldErrT := adtMeta(field)
				destructors = append(destructors, vpr.NewDomainFunc(
					names.DestructorAdtName(adtName, field.Name),
					[]vpr.AnyLocalVarDecl{adtDecl(fieldPos, fieldInfo, fieldErrT)},
					leafCtx.Typ(field.Typ),
					false,
					rt.None[string](),
					fieldPos, fieldInfo, adtName, fieldErrT,
				))
			}
		}

		// default
		defaultFunc = vpr.NewDomainFunc(
			names.DfltAdtValue(adtName),
			nil,
			adtT,
			false,
			rt.None[string](),
			aPos, aInfo, adtName, aErrT,
		)

		// tag
		tagFunc = vpr.NewDomainFunc(
			names.TagAdtFunction(adtName),
			[]vpr.AnyLocalVarDecl{adtDecl(aPos, aInfo, aErrT)},
			vpr.Int,
			false,
			rt.None[string](),
			aPos, aInfo, adtName, aErrT,
		)

		clauseTags = rt.Map1(adt.Clauses, func(clause *in.AdtClause) *vpr.DomainFunc {
			cPos, cInfo, cErrT := adtMeta(clause)
			return vpr.NewDomainFunc(
				names.AdtClauseTagFunction(adtName, clause.Name.GetName()),
				nil,
				vpr.Int,
				true,
				rt.None[string](),
				cPos, cInfo, adtName, cErrT,
			)
		})

		// axioms

		// forall fi1: Fi1, ... :: { X_clausei(fi1, ...) }
		//   X_tag(X_clausei(fi1, ...)) == X_clausei_tag() && X_Fi1(X_clausei(fi1, ...)) )) == fi1 && ...
		constructorAxioms := rt.Map1(adt.Clauses, func(clause *in.AdtClause) *vpr.AnonymousDomainAxiom {
			cPos, cInfo, cErrT := adtMeta(clause)
			clauseFieldDecls := fieldDecls(clause)
			args := rt.Map1(clauseFieldDecls, func(d *vpr.LocalVarDecl) vpr.Exp { return d.LocalVar() })
			clauseName := clause.Name.GetName()

			construct := constructor(clauseName, adtName, args, cPos, cInfo, cErrT)
			trigger := vpr.NewTrigger([]vpr.Exp{construct}, cPos, cInfo, cErrT)
			discriminatorOverConstructor := discriminator(clauseName, adtName, construct, cPos, cInfo, cErrT)
			destructorsOverConstructor := rt.Map1(clause.Args, func(field *in.Field) vpr.Exp {
				return destructor(field.Name, adtName, construct, leafCtx.Typ(field.Typ), cPos, cInfo, cErrT)
			})

			if len(clause.Args) != 0 {
				destructorEqArg := make([]vpr.Exp, 0, len(destructorsOverConstructor))
				for i, destructApp := range destructorsOverConstructor {
					destructorEqArg = append(destructorEqArg, vpr.NewEqCmp(destructApp, args[i], cPos, cInfo, cErrT))
				}

				return vpr.NewAnonymousDomainAxiom(
					vpr.NewForall(
						clauseFieldDecls,
						[]*vpr.Trigger{trigger},
						util.BigAnd(append([]vpr.Exp{discriminatorOverConstructor}, destructorEqArg...), cPos, cInfo, cErrT),
						cPos, cInfo, cErrT,
					),
					cPos, cInfo, adtName, cErrT,
				)
			}
			return vpr.NewAnonymousDomainAxiom(discriminatorOverConstructor, cPos, cInfo, adtName, cErrT)
		})

		// forall t: X :: {X_clausei_fi1(t)}...{X_clausei_fiN(t)}
		//    X_tag(t) == X_clausei_tag() ==> t == X_clausei(X_clausei_fi1(t), ...)
		var destructorAxioms []*vpr.AnonymousDomainAxiom
		for _, clause := range adt.Clauses {
			if len(clause.Args) == 0 {
				continue
			}
			cPos, cInfo, cErrT := adtMeta(clause)
			clauseName := clause.Name.GetName()
			variableDecl := adtDecl(cPos, cInfo, cErrT)
			variable := variableDecl.LocalVar()
			destructorsOverVar := rt.Map1(clause.Args, func(field *in.Field) vpr.Exp {
				return destructor(field.Name, adtName, variable, leafCtx.Typ(field.Typ), cPos, cInfo, cErrT)
			})

			destructorAxioms = append(destructorAxioms, vpr.NewAnonymousDomainAxiom(
				vpr.NewForall(
					[]*vpr.LocalVarDecl{variableDecl},
					rt.Map1(destructorsOverVar, func(d vpr.Exp) *vpr.Trigger {
						return vpr.NewTrigger([]vpr.Exp{d}, cPos, cInfo, cErrT)
					}),
					vpr.NewImplies(
						discriminator(clauseName, adtName, variable, cPos, cInfo, cErrT),
						vpr.NewEqCmp(
							variable,
							constructor(clauseName, adtName, destructorsOverVar, cPos, cInfo, cErrT),
							cPos, cInfo, cErrT,
						),
						cPos, cInfo, cErrT,
					),
					cPos, cInfo, cErrT,
				),
				cPos, cInfo, adtName, cErrT,
			))
		}

		// forall t: X :: {X_tag(t)} t == X_clause1(X_clause1_f11(t), ...) || t == ...
		exclusiveAxiom := func() *vpr.AnonymousDomainAxiom {
			variableDecl := adtDecl(aPos, aInfo, aErrT)
			variable := variableDecl.LocalVar()

			triggerExpression := tag(adtName, variable, aPos, aInfo, aErrT)
			trigger := vpr.NewTrigger([]vpr.Exp{triggerExpression}, aPos, aInfo, aErrT)

			equalities := rt.Map1(adt.Clauses, func(clause *in.AdtClause) vpr.Exp {
				cPos, cInfo, cErrT := adtMeta(clause)
				clauseName := clause.Name.GetName()
				return vpr.NewEqCmp(
					variable,
					constructor(clauseName, adtName, rt.Map1(clause.Args, func(field *in.Field) vpr.Exp {
						argPos, argInfo, argErrT := adtMeta(field)
						return destructor(field.Name, adtName, variable, leafCtx.Typ(field.Typ), argPos, argInfo, argErrT)
					}), cPos, cInfo, cErrT),
					cPos, cInfo, cErrT,
				)
			})

			return vpr.NewAnonymousDomainAxiom(
				vpr.NewForall([]*vpr.LocalVarDecl{variableDecl}, []*vpr.Trigger{trigger}, util.BigOr(equalities, aPos, aInfo, aErrT), aPos, aInfo, aErrT),
				aPos, aInfo, adtName, aErrT,
			)
		}()

		// rank function for ADTs, as axiomatized in Paul Dahlke's thesis - section 5.3.2 of
		// https://ethz.ch/content/dam/ethz/special-interest/infk/chair-program-method/pm/documents/Education/Theses/Paul_Dahlke_BA_Report.pdf
		rankFunc := adtRankFunc(adtName, aPos, aInfo, aErrT)
		rankAxioms := func() []*vpr.AnonymousDomainAxiom {
			// the following axiom is useful for Gobra to easily infer that there is a lower bound
			// on the values produced by rank:
			// forall x X :: {rank(x)} 0 <= rank(x)
			rankIsBounded := func() *vpr.AnonymousDomainAxiom {
				variableDecl := vpr.NewLocalVarDecl("x", adtT, aPos, aInfo, aErrT)
				rankApp := applyRankFunc(adtName, variableDecl.LocalVar(), aPos, aInfo, aErrT)
				trigger := vpr.NewTrigger([]vpr.Exp{rankApp}, aPos, aInfo, aErrT)
				body := vpr.NewForall(
					[]*vpr.LocalVarDecl{variableDecl},
					[]*vpr.Trigger{trigger},
					vpr.NewLeCmp(vpr.NewIntLit(big.NewInt(0), aPos, aInfo, aErrT), rankApp, aPos, aInfo, aErrT),
					aPos, aInfo, aErrT,
				)
				return vpr.NewAnonymousDomainAxiom(body, aPos, aInfo, adtName, aErrT)
			}()

			// for every parameter pi of a constructor C with arity n, if pi has an ADT type:
			//   forall p1, ..., pn ==> rank(pi) < rank(C(p1, ..., pi, ..., pn))
			var defsRankPerClause []*vpr.AnonymousDomainAxiom
			for i, clause := range adt.Clauses {
				cons := constructors[i]
				variables := fieldDecls(clause)
				constApp := vpr.NewDomainFuncApp(
					cons.Name(),
					rt.Map1(variables, func(d *vpr.LocalVarDecl) vpr.Exp { return d.LocalVar() }),
					rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
					aPos, aInfo, adtT, adtName, aErrT,
				)
				rankOfConst := applyRankFunc(adtName, constApp, aPos, aInfo, aErrT) // rank(C(p1, ..., pn))
				trigger := vpr.NewTrigger([]vpr.Exp{rankOfConst}, aPos, aInfo, aErrT)
				// Scala first maps every argument to its underlying type, then zips
				// that vector with the declarations, before collecting rank axioms.
				underlyingTypes := rt.Map1(clause.Args, func(arg *in.Field) in.Type {
					return context.UnderlyingType(ctx, arg.GetTyp())
				})
				for _, pair := range rt.Zip(underlyingTypes, variables) {
					if inVarT, isAdt := pair.F1.(*in.AdtT); isAdt {
						vprVar := pair.F2
						// selects the appropriate rank function according to the ADT type
						rankOfParam := applyRankFunc(inVarT.Name, vprVar.LocalVar(), aPos, aInfo, aErrT) // rank(pi)
						body := vpr.NewLtCmp(rankOfParam, rankOfConst, aPos, aInfo, aErrT)
						axExp := vpr.NewForall(variables, []*vpr.Trigger{trigger}, body, aPos, aInfo, aErrT)
						defsRankPerClause = append(defsRankPerClause, vpr.NewAnonymousDomainAxiom(axExp, aPos, aInfo, adtName, aErrT))
					}
				}
			}
			return append([]*vpr.AnonymousDomainAxiom{rankIsBounded}, defsRankPerClause...)
		}()

		// functions = (defaultFunc +: rankFunc +: tagFunc +: clauseTags) ++ constructors ++ destructors
		functions := make([]*vpr.DomainFunc, 0, 3+len(clauseTags)+len(constructors)+len(destructors))
		functions = append(functions, defaultFunc, rankFunc, tagFunc)
		functions = append(functions, clauseTags...)
		functions = append(functions, constructors...)
		functions = append(functions, destructors...)


		// axioms = (exclusiveAxiom +: constructorAxioms) ++ destructorAxioms ++ rankAxioms
		axioms := make([]vpr.DomainAxiom, 0, 1+len(constructorAxioms)+len(destructorAxioms)+len(rankAxioms))
		axioms = append(axioms, exclusiveAxiom)
		axioms = append(axioms, rt.Up[vpr.DomainAxiom](constructorAxioms)...)
		axioms = append(axioms, rt.Up[vpr.DomainAxiom](destructorAxioms)...)
		axioms = append(axioms, rt.Up[vpr.DomainAxiom](rankAxioms)...)

		domain := vpr.NewDomain(adtName, functions, axioms, nil, rt.None[rt.Map[string, string]](), aPos, aInfo, aErrT)
		// ml.unit(Vector(vpr.Domain(...)))
		return util.MemberCreate[[]vpr.Member](nil, []vpr.Member{domain}), true
	}
}

// adtRankFuncName mirrors Scala's s"rank$$$adtName".
func adtRankFuncName(adtName string) string { return "rank$" + adtName }

// adtRankFunc is the Go port of private def adtRankFunc(adtName)(pos, info, errT).
func adtRankFunc(adtName string, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFunc {
	funcName := adtRankFuncName(adtName)
	adtT := adtType(adtName)
	variableDecl := vpr.NewLocalVarDecl("x", adtT, pos, info, errT)
	return vpr.NewDomainFunc(
		funcName,
		[]vpr.AnyLocalVarDecl{variableDecl},
		vpr.Int,
		false,
		rt.None[string](),
		pos, info, adtName, errT,
	)
}

// applyRankFunc is the Go port of private def applyRankFunc(adtName, arg)(pos, info, errT).
func applyRankFunc(adtName string, arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) *vpr.DomainFuncApp {
	return vpr.NewDomainFuncApp(
		adtRankFuncName(adtName),
		[]vpr.Exp{arg},
		rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
		pos, info, vpr.Int, adtName, errT,
	)
}

// Expression encodes expressions as values that do not occupy some identifiable location in memory.
//
// [ dflt(adt{N}) ] -> N_default()
// [ C{args}: adt{N} ] -> N_C([args])
// [ (e: adt{N}).isC ] -> N_tag([e]) == N_C_tag()
// [ (e: adt{N}).f ] -> N_f([e])
func (e *AdtEncoding) Expression(leafCtx combinators.Context) rt.PF[in.Expr, util.CodeWriter[vpr.Exp]] {
	return rt.OrElse(func(x in.Expr) (util.CodeWriter[vpr.Exp], bool) {
		ctx := any(leafCtx).(context.Context)
		switch n := x.(type) {
		// case (e: in.DfltVal) :: ctx.Adt(a) / Exclusive => unit(withSrc(defaultVal(a.name), e))
		// case (e: in.DfltVal) :: ctx.AdtClause(a) / Exclusive => unit(withSrc(defaultVal(a.adtT.name), e))
		case *in.DfltVal:
			typ := n.GetTyp()
			if typ.GetAddressability() == theory.Exclusive {
				if a, ok := context.MatchAdt(ctx, typ); ok {
					pos, info, errT := adtMeta(n)
					return util.UnitWriter[util.CodeKind](defaultVal(a.Name, pos, info, errT)), true
				}
				if a, ok := context.MatchAdtClause(ctx, typ); ok {
					pos, info, errT := adtMeta(n)
					return util.UnitWriter[util.CodeKind](defaultVal(a.AdtT.Name, pos, info, errT)), true
				}
			}
			return util.CodeWriter[vpr.Exp]{}, false

		// case ac: in.AdtConstructorLit =>
		//   for { args <- sequence(ac.args map ctx.expression) } yield withSrc(constructor(ac.clause.name, ac.clause.adtName, args), ac)
		case *in.AdtConstructorLit:
			return util.Map(util.SequenceWriters(rt.Map1(n.Args, func(arg in.Expr) util.CodeWriter[vpr.Exp] {
				return ctx.Expression(arg)
			})), func(args []vpr.Exp) vpr.Exp {
				clauseName, adtName := n.Clause.GetName(), n.Clause.AdtName
				pos, info, errT := adtMeta(n)
				return constructor(clauseName, adtName, args, pos, info, errT)
			}), true

		// case ad: in.AdtDiscriminator =>
		//   for { value <- ctx.expression(ad.base) } yield withSrc(discriminator(ad.clause.name, ad.clause.adtName, value), ad)
		case *in.AdtDiscriminator:
			return util.Map(ctx.Expression(n.Base), func(value vpr.Exp) vpr.Exp {
				clauseName, adtName := n.Clause.GetName(), n.Clause.AdtName
				pos, info, errT := adtMeta(n)
				return discriminator(clauseName, adtName, value, pos, info, errT)
			}), true

		// case ad: in.AdtDestructor =>
		//   val adtType = underlyingAdtType(ad.base.typ)(ctx)
		//   for { value <- ctx.expression(ad.base) } yield withSrc(destructor(ad.field.name, adtType.name, value, ctx.typ(ad.field.typ)), ad)
		case *in.AdtDestructor:
			adtT := underlyingAdtType(n.Base.GetTyp(), ctx)
			return util.Map(ctx.Expression(n.Base), func(value vpr.Exp) vpr.Exp {
				fieldName, adtName := n.Field.Name, adtT.Name
				fieldType := ctx.Typ(n.Field.GetTyp())
				pos, info, errT := adtMeta(n)
				return destructor(fieldName, adtName, value, fieldType, pos, info, errT)
			}), true

		// case p: in.PatternMatchExp => translatePatternMatchExp(p)(ctx)
		case *in.PatternMatchExp:
			return e.translatePatternMatchExp(n, ctx), true

		// case l@in.Length(expr :: ctx.Adt(a)) =>
		//   for { e <- ctx.expression(expr); rankApp = withSrc(applyRankFunc(a.name, e), l) } yield rankApp
		case *in.Length:
			a, ok := context.MatchAdt(ctx, n.Exp.GetTyp())
			if !ok {
				return util.CodeWriter[vpr.Exp]{}, false
			}
			return util.Map(ctx.Expression(n.Exp), func(ev vpr.Exp) vpr.Exp {
				adtName := a.Name
				pos, info, errT := adtMeta(n)
				return applyRankFunc(adtName, ev, pos, info, errT)
			}), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Expression(leafCtx))
}

// Assertion is the Go port of override def assertion(ctx).
func (e *AdtEncoding) Assertion(leafCtx combinators.Context) rt.PF[in.Assertion, util.CodeWriter[vpr.Exp]] {
	return rt.OrElse(func(x in.Assertion) (util.CodeWriter[vpr.Exp], bool) {
		if p, ok := x.(*in.PatternMatchAss); ok {
			ctx := any(leafCtx).(context.Context)
			return e.translatePatternMatchAss(p, ctx), true
		}
		return util.CodeWriter[vpr.Exp]{}, false
	}, e.LeafTypeEncoding.Assertion(leafCtx))
}

// Statement is the Go port of override def statement(ctx).
func (e *AdtEncoding) Statement(leafCtx combinators.Context) rt.PF[in.Stmt, util.CodeWriter[vpr.Stmt]] {
	return rt.OrElse(func(x in.Stmt) (util.CodeWriter[vpr.Stmt], bool) {
		if p, ok := x.(*in.PatternMatchStmt); ok {
			ctx := any(leafCtx).(context.Context)
			return e.translatePatternMatch(p, ctx), true
		}
		return util.CodeWriter[vpr.Stmt]{}, false
	}, e.LeafTypeEncoding.Statement(leafCtx))
}

// pattern matching

// translatePatternMatch is the Go port of def translatePatternMatch(s)(ctx).
//
// [e match { case p1: s1; ... }] ->
//
//	var b: Bool = false
//
//	if Check(p1,e && !b) {
//	  b := true
//	  Assign(p1,e)
//	  [s1]
//	}
//
//	...
//
//	// if strict is true
//	assert b
func (e AdtEncoding) translatePatternMatch(s *in.PatternMatchStmt, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	sPos, sInfo, sErrT := adtMeta(s)

	// var b: Bool
	name, ok := ctx.FreshNames().Next()
	if !ok {
		panic(rt.NewNoSuchElementException("next on empty iterator"))
	}
	checkExVarDecl := vpr.NewLocalVarDecl(name, vpr.Bool, sPos, sInfo, sErrT)
	checkExVar := checkExVarDecl.LocalVar()

	// b := false
	initialExVar := vpr.NewLocalVarAssign(checkExVar, vpr.NewFalseLit(sPos, sInfo, sErrT), sPos, sInfo, sErrT)

	// b := true
	setExVar := func(p vpr.Position, i vpr.Info, ev vpr.ErrorTrafo) util.CodeWriter[*vpr.LocalVarAssign] {
		return util.UnitWriter[util.CodeKind](vpr.NewLocalVarAssign(checkExVar, vpr.NewTrueLit(p, i, ev), p, i, ev))
	}

	translateCase := func(c *in.PatternMatchCaseStmt) util.CodeWriter[vpr.Stmt] {
		cPos, cInfo, cErrT := adtMeta(c)
		// seqn(for { check <- ...; setExVarV <- ...; ass <- ...; body <- ... } yield vpr.If(...))
		return util.CodeSeqn(util.FlatMap(e.translateMatchPatternCheck(s.Exp, c.MExp, ctx), func(check vpr.Exp) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(setExVar(cPos, cInfo, cErrT), func(setExVarV *vpr.LocalVarAssign) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(e.translateMatchPatternDeclarations(s.Exp, c.MExp, ctx), func(ass vpr.Stmt) util.CodeWriter[vpr.Stmt] {
					return util.Map(ctx.Statement(c.Body), func(body vpr.Stmt) vpr.Stmt {
						return vpr.NewIf(
							// Check(pi, e) && !b
							vpr.NewAnd(check, vpr.NewNot(checkExVar, cPos, cInfo, cErrT), cPos, cInfo, cErrT),
							// b := true; Assign(pi, e); [si]
							vpr.NewSeqn([]vpr.Stmt{setExVarV, ass, body}, nil, cPos, cInfo, cErrT),
							// empty else
							vpr.NewSeqn(nil, nil, cPos, cInfo, cErrT),
							cPos, cInfo, cErrT,
						)
					})
				})
			})
		}))
	}

	// for {
	//   _ <- local(checkExVarDecl)
	//   _ <- write(initialExVar)
	//   cs <- sequence(s.cases map translateCase)
	//   _ <- write(cs: _*)
	//   _ <- if (s.strict) assert(checkExVar, (info, _) => MatchError(info)) else unit(())
	// } yield vu.nop(sPos, sInfo, sErrT)
	return util.FlatMap(util.CodeLocal(checkExVarDecl), func(util.Unit) util.CodeWriter[vpr.Stmt] {
		return util.FlatMap(util.CodeWrite(initialExVar), func(util.Unit) util.CodeWriter[vpr.Stmt] {
			return util.FlatMap(util.SequenceWriters(rt.Map1(s.Cases, translateCase)), func(cs []vpr.Stmt) util.CodeWriter[vpr.Stmt] {
				return util.FlatMap(util.CodeWrite(cs...), func(util.Unit) util.CodeWriter[vpr.Stmt] {
                    if e.sourceMode{
                        // AdtEncoding.scala418: the conditional Writer
                        // is demanded after write(cs: _*). In the false
                        // branch neither Assert nor ErrorTransformer is
                        // constructed, nor is the source Writer owner probed.
                        var strict util.CodeWriter[util.Unit]
                        if s.Strict{
                            strict=util.CodeAssertStmtInContext(ctx,checkExVar,func(info util.VerifierInfo,_ util.ErrorReason)reporting.VerificationError{
                                return reporting.NewMatchError(info)
                            })
                        }else{
                            strict=util.UnitWriter[util.CodeKind](util.Unit{})
                        }
                        // Final source generator uses map/yield, not
                        // FlatMap with an added empty Writer/combined sum.
                        return util.Map(strict,func(util.Unit)vpr.Stmt{
                            return util.Nop(sPos,sInfo,sErrT)
                        })
                    }
					strict := util.CodeAssertStmtInContext(ctx,checkExVar, func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
						return reporting.NewMatchError(info)
					})
					if s.Strict {
						return util.FlatMap(strict, func(util.Unit) util.CodeWriter[vpr.Stmt] {
							return util.UnitWriter[util.CodeKind, vpr.Stmt](util.Nop(sPos, sInfo, sErrT))
						})
					}
					return util.UnitWriter[util.CodeKind, vpr.Stmt](util.Nop(sPos, sInfo, sErrT))
				})
			})
		})
	})
}

// translatePatternMatchExp is the Go port of def translatePatternMatchExp(e)(ctx).
//
// [e match { case1 p1: e1; ...; caseN pN: eN }] ->
//
//	asserting Check(p1, e) || ... || Check(pN, e) in Match(case1 p1: e1; ...; caseN pN: eN; default: dflt(T), e)
//
// [e match { case1 p1: e1; ...; caseN pN: eN; default: e_ }] ->
//
//	Match(case1 p1: e1; ...; caseN pN: eN; default: e_, e)
//
// Match(default: e_, e) -> e_
// Match(case1 p1: e1; ...; caseN pN: eN; default: e_, e) ->
//
//	Check(p1, e) ? AssignIn(p1, e, [e1]) : Match(case p2: e2; ...; caseN pN: eN; default: e_, e)
func (e AdtEncoding) translatePatternMatchExp(pm *in.PatternMatchExp, ctx context.Context) util.CodeWriter[vpr.Exp] {
	var translateCases func(cases []*in.PatternMatchCaseExp, dflt in.Expr) util.CodeWriter[vpr.Exp]
	translateCases = func(cases []*in.PatternMatchCaseExp, dflt in.Expr) util.CodeWriter[vpr.Exp] {
		if len(cases) == 0 {
			return ctx.Expression(dflt)
		}
		c := cases[0]
		cs := cases[1:]
		ePos, eInfo, eErrT := adtMeta(c)
		// for { check <- ...; body <- ...; decl <- ...; el <- translateCases(cs, dflt) } yield vpr.CondExp(check, decl, el)(...)
		return util.FlatMap(e.translateMatchPatternCheck(pm.Exp, c.MExp, ctx), func(check vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(ctx.Expression(c.Exp), func(body vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.FlatMap(e.declareIn(pm.Exp, c.MExp, body, ctx), func(decl vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(translateCases(cs, dflt), func(el vpr.Exp) vpr.Exp {
						return vpr.NewCondExp(check, decl, el, ePos, eInfo, eErrT)
					})
				})
			})
		})
	}

	if pm.Default.Defined {
		return translateCases(pm.Cases, pm.Default.Value)
	}
	pos, info, errT := adtMeta(pm)

	// sequence(e.cases.map(c => translateMatchPatternCheck(e.exp, c.mExp)(ctx))).map(vu.bigOr(_)(pos, info, errT))
	checkExpressionMatchesOnePattern := util.Map(
		util.SequenceWriters(rt.Map1(pm.Cases, func(c *in.PatternMatchCaseExp) util.CodeWriter[vpr.Exp] {
			return e.translateMatchPatternCheck(pm.Exp, c.MExp, ctx)
		})),
		func(checks []vpr.Exp) vpr.Exp { return util.BigOr(checks, pos, info, errT) },
	)

	// for { matching <- translateCases(e.cases, in.DfltVal(e.typ)(e.info));
	//       checks <- checkExpressionMatchesOnePattern;
	//       checkedMatching <- assert(checks, matching, (info, _) => MatchError(info))(ctx) } yield checkedMatching
	return util.FlatMap(translateCases(pm.Cases, in.NewDfltVal(pm.Typ, pm.GetInfo())), func(matching vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.FlatMap(checkExpressionMatchesOnePattern, func(checks vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.CodeAssertExp(checks, matching, func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
				return reporting.NewMatchError(info)
			}, ctx)
		})
	})
}

// translatePatternMatchAss is the Go port of def translatePatternMatchAss(e)(ctx).
//
// [e match { case1 p1: e1; ...; caseN pN: eN }] ->
//
//	asserting Check(p1, e) || ... || Check(pN, e) in Match(case1 p1: e1; ...; caseN pN: eN; default: dflt(T), e)
//
// [e match { case1 p1: e1; ...; caseN pN: eN; default: e_ }] ->
//
//	Match(case1 p1: e1; ...; caseN pN: eN; default: e_, e)
//
// Match(default: e_, e) -> e_
// Match(case1 p1: e1; ...; caseN pN: eN; default: e_, e) ->
//
//	Check(p1, e) ? AssignIn(p1, e, [e1]) : Match(case p2: e2; ...; caseN pN: eN; default: e_, e)
func (e AdtEncoding) translatePatternMatchAss(pm *in.PatternMatchAss, ctx context.Context) util.CodeWriter[vpr.Exp] {
	var translateCases func(cases []*in.PatternMatchCaseAss, dflt in.Assertion) util.CodeWriter[vpr.Exp]
	translateCases = func(cases []*in.PatternMatchCaseAss, dflt in.Assertion) util.CodeWriter[vpr.Exp] {
		if len(cases) == 0 {
			return ctx.Assertion(dflt)
		}
		c := cases[0]
		cs := cases[1:]
		ePos, eInfo, eErrT := adtMeta(c)
		return util.FlatMap(e.translateMatchPatternCheck(pm.Exp, c.MExp, ctx), func(check vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.FlatMap(ctx.Assertion(c.Ass), func(body vpr.Exp) util.CodeWriter[vpr.Exp] {
				return util.FlatMap(e.declareIn(pm.Exp, c.MExp, body, ctx), func(decl vpr.Exp) util.CodeWriter[vpr.Exp] {
					return util.Map(translateCases(cs, dflt), func(el vpr.Exp) vpr.Exp {
						return vpr.NewCondExp(check, decl, el, ePos, eInfo, eErrT)
					})
				})
			})
		})
	}

	if pm.Default.Defined {
		return translateCases(pm.Cases, pm.Default.Value)
	}
	pos, info, errT := adtMeta(pm)

	checkExpressionMatchesOnePattern := util.Map(
		util.SequenceWriters(rt.Map1(pm.Cases, func(c *in.PatternMatchCaseAss) util.CodeWriter[vpr.Exp] {
			return e.translateMatchPatternCheck(pm.Exp, c.MExp, ctx)
		})),
		func(checks []vpr.Exp) vpr.Exp { return util.BigOr(checks, pos, info, errT) },
	)

	// matching <- translateCases(e.cases, in.ExprAssertion(in.BoolLit(b = true)(e.info))(e.info))
	dfltAss := in.NewExprAssertion(in.NewBoolLit(true, pm.GetInfo()), pm.GetInfo())
	return util.FlatMap(translateCases(pm.Cases, dfltAss), func(matching vpr.Exp) util.CodeWriter[vpr.Exp] {
		return util.FlatMap(checkExpressionMatchesOnePattern, func(checks vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.CodeAssertExp(checks, matching, func(info util.VerifierInfo, _ util.ErrorReason) reporting.VerificationError {
				return reporting.NewMatchError(info)
			}, ctx)
		})
	})
}

// translateMatchPatternCheck encodes the check whether `expr` matches pattern.
// It is the Go port of def translateMatchPatternCheck(expr, pattern)(ctx).
//
// Check(_, e) -> true
// Check(x, e) -> true
// Check(`v`, e) -> [v] == [e]
// Check(C{f1: p1, ...}, e) -> [e.isC] && Check(p1, e.f1) && ...
func (e AdtEncoding) translateMatchPatternCheck(expr in.Expr, pattern in.MatchPattern, ctx context.Context) util.CodeWriter[vpr.Exp] {
	pos, info, errT := adtMeta(pattern)

	switch p := pattern.(type) {
	// case _: in.MatchBindVar | _: in.MatchWildcard => unit(vpr.TrueLit()(pos,info,errT))
	case *in.MatchBindVar, *in.MatchWildcard:
		return util.UnitWriter[util.CodeKind, vpr.Exp](vpr.NewTrueLit(pos, info, errT))

	// case in.MatchValue(exp) => for { e1 <- ctx.expression(exp); e2 <- ctx.expression(expr) } yield vpr.EqCmp(e1, e2)(pos, info, errT)
	case *in.MatchValue:
		return util.FlatMap(ctx.Expression(p.Exp), func(e1 vpr.Exp) util.CodeWriter[vpr.Exp] {
			return util.Map(ctx.Expression(expr), func(e2 vpr.Exp) vpr.Exp {
				return vpr.NewEqCmp(e1, e2, pos, info, errT)
			})
		})

	// case in.MatchAdt(clause, patternArgs) =>
	//   val destructorOverExp = clause.fields.map(f => in.AdtDestructor(expr, f)(expr.info))
	//   for {
	//     eV <- ctx.expression(expr)
	//     discr = discriminator(clause.name, clause.adtT.name, eV)(pos, info, errT)
	//     rec <- sequence((destructorOverExp zip patternArgs) map { case (e, p) => translateMatchPatternCheck(e,p)(ctx)} )
	//   } yield vu.bigAnd(discr +: rec)(pos, info, errT)
	case *in.MatchAdt:
		clause := p.Clause
		destructorOverExp := rt.Map1(clause.Fields, func(f *in.Field) in.Expr {
			return in.NewAdtDestructor(expr, f, expr.GetInfo())
		})
		patternArgs := p.Expr
		return util.FlatMap(ctx.Expression(expr), func(eV vpr.Exp) util.CodeWriter[vpr.Exp] {
			discr := discriminator(clause.Name, clause.AdtT.Name, eV, pos, info, errT)
			return util.Map(util.SequenceWriters(zipWith(destructorOverExp, patternArgs, func(d in.Expr, pat in.MatchPattern) util.CodeWriter[vpr.Exp] {
				return e.translateMatchPatternCheck(d, pat, ctx)
			})), func(rec []vpr.Exp) vpr.Exp {
				return util.BigAnd(append([]vpr.Exp{discr}, rec...), pos, info, errT)
			})
		})
	}
	panic(fmt.Sprintf("unreachable: unknown match pattern %T", pattern))
}

// translateMatchPatternDeclarations is the Go port of def translateMatchPatternDeclarations(expr, pattern)(ctx).
//
// Assign(_, e) -> nop
// Assign(`v`, e) -> nop
// Assign(x, e) -> var x; x = [e]
// Assign(C{f1: p1, ...}, e) -> Assign(p1, e.f1); Assign(p2, e.f2); ...
func (e AdtEncoding) translateMatchPatternDeclarations(expr in.Expr, pattern in.MatchPattern, ctx context.Context) util.CodeWriter[vpr.Stmt] {
	mPos, mInfo, mErrT := adtMeta(pattern)

	switch p := pattern.(type) {
	// case _ : in.MatchValue | _: in.MatchWildcard => unit(vu.nop(mPos, mInfo, mErrT))
	case *in.MatchValue, *in.MatchWildcard:
		return util.UnitWriter[util.CodeKind, vpr.Stmt](util.Nop(mPos, mInfo, mErrT))

	// case in.MatchBindVar(name, typ) =>
	//   val t = ctx.typ(typ)
	//   for {
	//     e <- ctx.expression(expr)
	//     v = vpr.LocalVarDecl(name, t)(mPos, mInfo, mErrT)
	//     _ <- local(v) // definition of locals is propagated to body of match case
	//     a = vpr.LocalVarAssign(vpr.LocalVar(name, t)(mPos, mInfo, mErrT), e)(mPos, mInfo, mErrT)
	//   } yield a
	case *in.MatchBindVar:
		t := ctx.Typ(p.Typ)
		return util.FlatMap(ctx.Expression(expr), func(ev vpr.Exp) util.CodeWriter[vpr.Stmt] {
			v := vpr.NewLocalVarDecl(p.Name, t, mPos, mInfo, mErrT)
			return util.FlatMap(util.CodeLocal(v), func(util.Unit) util.CodeWriter[vpr.Stmt] { // definition of locals is propagated to body of match case
				a := vpr.NewLocalVarAssign(vpr.NewLocalVar(p.Name, t, mPos, mInfo, mErrT), ev, mPos, mInfo, mErrT)
				return util.UnitWriter[util.CodeKind, vpr.Stmt](a)
			})
		})

	// case in.MatchAdt(clause, exprs) =>
	//   val destructorOverExp = clause.fields.map(f => in.AdtDestructor(expr, f)(pattern.info))
	//   val recAss = (destructorOverExp zip exprs) map { case (e, p) => translateMatchPatternDeclarations(e,p)(ctx) }
	//   sequence(recAss).map(vpr.Seqn(_, Seq.empty)(mPos, mInfo, mErrT))
	case *in.MatchAdt:
		clause := p.Clause
		destructorOverExp := rt.Map1(clause.Fields, func(f *in.Field) in.Expr {
			return in.NewAdtDestructor(expr, f, pattern.GetInfo())
		})
		exprs := p.Expr
		recAss := zipWith(destructorOverExp, exprs, func(d in.Expr, pat in.MatchPattern) util.CodeWriter[vpr.Stmt] {
			return e.translateMatchPatternDeclarations(d, pat, ctx)
		})
		return util.Map(util.SequenceWriters(recAss), func(ss []vpr.Stmt) vpr.Stmt {
			return vpr.NewSeqn(ss, nil, mPos, mInfo, mErrT)
		})
	}
	panic(fmt.Sprintf("unreachable: unknown match pattern %T", pattern))
}

// declareIn is the Go port of def declareIn(e, p, z)(ctx).
//
// AssignIn(_, e, z) -> z
// AssignIn(`v`, e, z) -> z
// AssignIn(x, e, z) -> let x == ([e]) in z
// AssignIn(C{f1: p1, ...}, e, z) -> AssignIn(p1, e.f1, AssignIn(p2, e.f2, ...z))
func (e AdtEncoding) declareIn(ev in.Expr, p in.MatchPattern, z vpr.Exp, ctx context.Context) util.CodeWriter[vpr.Exp] {
	pos, info, errT := adtMeta(p)

	switch pat := p.(type) {
	// case _: in.MatchValue | _: in.MatchWildcard => unit(z)
	case *in.MatchValue, *in.MatchWildcard:
		return util.UnitWriter[util.CodeKind](z)

	// case in.MatchBindVar(name, typ) => for { eV <- ctx.expression(e) } yield vpr.Let(vpr.LocalVarDecl(name, ctx.typ(typ))(pos, info, errT), eV, z)(pos, info, errT)
	case *in.MatchBindVar:
		return util.Map(ctx.Expression(ev), func(eV vpr.Exp) vpr.Exp {
			return vpr.NewLet(vpr.NewLocalVarDecl(pat.Name, ctx.Typ(pat.Typ), pos, info, errT), eV, z, pos, info, errT)
		})

	// case in.MatchAdt(clause, expr) =>
	//   val destructorOverExp = clause.fields.map(f => in.AdtDestructor(e, f)(e.info))
	//   (destructorOverExp zip expr).foldRight(unit(z))((des, acc) => for { v <- acc; d <- declareIn(des._1, des._2, v)(ctx) } yield d)
	case *in.MatchAdt:
		clause := pat.Clause
		destructorOverExp := rt.Map1(clause.Fields, func(f *in.Field) in.Expr {
			return in.NewAdtDestructor(ev, f, ev.GetInfo())
		})
		pairs := rt.Zip(destructorOverExp, pat.Expr)
		acc := util.UnitWriter[util.CodeKind](z)
		for i := len(pairs) - 1; i >= 0; i-- {
			// foldRight over the pairs produced by Scala zip.
			des, sub := pairs[i].F1, pairs[i].F2
			prev := acc
			acc = util.FlatMap(prev, func(v vpr.Exp) util.CodeWriter[vpr.Exp] {
				return e.declareIn(des, sub, v, ctx)
			})
		}
		return acc
	}
	panic(fmt.Sprintf("unreachable: unknown match pattern %T", p))
}

// constructor, destructor, discriminator, tag, default

// constructor encodes adtName_clauseName(args). It is the Go port of the Scala private def constructor.
func constructor(clauseName, adtName string, args []vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return vpr.NewDomainFuncApp(
		names.ConstructorAdtName(adtName, clauseName),
		args,
		rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
		pos, info, adtType(adtName), adtName, errT,
	)
}

// destructor encodes adtName_fieldName(arg). It is the Go port of the Scala private def destructor.
func destructor(fieldName, adtName string, arg vpr.Exp, fieldType vpr.Type, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return vpr.NewDomainFuncApp(
		names.DestructorAdtName(adtName, fieldName),
		[]vpr.Exp{arg},
		rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
		pos, info, fieldType, adtName, errT,
	)
}

// discriminator encodes adtName_tag(arg) == adtName_clauseName_tag(). It is the Go port of the
// Scala private def discriminator.
func discriminator(clauseName, adtName string, arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return vpr.NewEqCmp(
		tag(adtName, arg, pos, info, errT),
		clauseTag(clauseName, adtName, pos, info, errT),
		pos, info, errT,
	)
}

// tag encodes adtName_tag(arg). It is the Go port of the Scala private def tag.
func tag(adtName string, arg vpr.Exp, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return vpr.NewDomainFuncApp(
		names.TagAdtFunction(adtName),
		[]vpr.Exp{arg},
		rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
		pos, info, vpr.Int, adtName, errT,
	)
}

// clauseTag encodes adtName_clauseName_tag(). It is the Go port of the Scala private def clauseTag.
func clauseTag(clauseName, adtName string, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return vpr.NewDomainFuncApp(
		names.AdtClauseTagFunction(adtName, clauseName),
		nil,
		rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
		pos, info, vpr.Int, adtName, errT,
	)
}

// defaultVal encodes adtName_default(). It is the Go port of the Scala def defaultVal.
func defaultVal(adtName string, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
	return vpr.NewDomainFuncApp(
		names.DfltAdtValue(adtName),
		nil,
		rt.EmptyMap[*vpr.TypeVar, vpr.Type](),
		pos, info, adtType(adtName), adtName, errT,
	)
}

// auxiliary functions

// underlyingAdtType is the Go port of the Scala private def underlyingAdtType(t)(ctx).
func underlyingAdtType(t in.Type, ctx context.Context) *in.AdtT {
	switch ut := context.UnderlyingType(ctx, t).(type) {
	case *in.AdtT:
		return ut
	case *in.AdtClauseT:
		return ut.AdtT
	default:
		gobrautil.Violation(fmt.Sprintf("expected adt type, but got %v", ut))
		return nil
	}
}

// zipWith mirrors Vector.zip followed by a map over the pairs (pairing stops at the shorter vector).
func zipWith[A, B, C any](xs []A, ys []B, f func(A, B) C) []C {
	n := len(xs)
	if len(ys) < n {
		n = len(ys)
	}
	res := make([]C, 0, n)
	for i := 0; i < n; i++ {
		res = append(res, f(xs[i], ys[i]))
	}
	return res
}
