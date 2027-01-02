// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/adt/AdtPlugin.scala

package silver

import (
	"regexp"
	"strings"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

// AdtPlugin is the class AdtPlugin(reporter, logger, config, fp: FastParser) extends SilverPlugin with ParserPluginTemplate.
type AdtPlugin struct {
	SilverPluginBase
 sourceDefault *sourceDefaultPluginOwner
	ParserPluginTemplateBase
	config SilFrontendConfig
	fp     *FastParser
	// derivesImported is set during the BeforeParse method.
	derivesImported bool
}

func NewAdtPlugin(reporter Reporter, logger *logging.Logger, config SilFrontendConfig, fp *FastParser) *AdtPlugin {
	x := &AdtPlugin{config: config, fp: fp}
	x.InitSelf(x)
	return x
}

func (x *AdtPlugin) isTerminationPluginActive() bool {
	no := func() bool { return false }
	return x.config != nil && !x.config.DisableTerminationPlugin().ToOption().GetOrElse(no) &&
		(!x.config.DisableDefaultPlugins().ToOption().GetOrElse(no) ||
			rt.Contains(strings.Split(x.config.Plugin().ToOption().GetOrElse(func() string { return "" }), ":"), "viper.silver.plugin.standard.termination.TerminationPlugin"))
}

// BeforeParse is override def beforeParse(input: String, isImported: Boolean): String.
func (x *AdtPlugin) BeforeParse(input string, isImported bool) string {
	if x.deactivated() {
		return input
	}

	if !isImported {
		// Add new parser adt declaration keyword
		x.fp.ParserExtension().AddNewKeywords(rt.SetOf[PKeyword](PAdtKeyword, PDerivesKeyword, PWithoutKeyword))
		// Add new parser for adt declaration
		x.fp.ParserExtension().AddNewDeclAtEnd(fastparse.Map(x.AdtDecl(), func(f func(*PAnnotationsPosition) *PAdt) func(*PAnnotationsPosition) PMember {
			return func(ap *PAnnotationsPosition) PMember { return f(ap) }
		}))
	}
	x.setDerivesImported(input)
	return input
}

func (x *AdtPlugin) deactivated() bool {
	return x.config != nil && x.config.DisableAdtPlugin().ToOption().GetOrElse(func() bool { return false })
}

// adtPluginDerivesImport is the regex "import[\\s]+<adt\\/derives\\.vpr>"; Java's \s also matches a vertical tab.
var adtPluginDerivesImport = regexp.MustCompile(`import[\s\x0B]+<adt/derives\.vpr>`)

func (x *AdtPlugin) setDerivesImported(input string) {
	if adtPluginDerivesImport.MatchString(input) {
		x.derivesImported = true
	}
}

// AdtDecl is the parser for ADT declaration.
//
// Example of a List:
//
//	adt List[T] {
//	  Nil()
//	  Cons(value: T, tail: List[T])
//	}
func (x *AdtPlugin) AdtDecl() fastparse.P[func(*PAnnotationsPosition) *PAdt] {
	type head = rt.Tuple4[*PReserved, *PIdnDef, rt.Option[*PGrouped[*PDelimited[*PTypeVarDecl, *PReserved]]], *PAdtSeq[*PAdtConstructor]]
	type parts = rt.Tuple2[head, rt.Option[*PAdtDeriving]]
	b := x.fp.Base()
	return fastparse.Map(fastparse.Def("adtDecl", func() fastparse.P[parts] {
		decl := fpSeq4(fastparse.Def("adtDecl", func() fastparse.P[*PReserved] { return b.reservedKw(PAdtKeyword) }), b.Idndef(), fastparse.Opt(b.TypeList(b.DomainTypeVarDecl())), x.AdtConstructorDecls())
		return fastparse.Seq2NW(decl, fastparse.Opt(fpLw(x.AdtDerivesDecl())))
	}), func(t parts) func(*PAnnotationsPosition) *PAdt {
		return func(ap *PAnnotationsPosition) *PAdt {
			return NewPAdt(ap.Annotations(), t.F1.F1, t.F1.F2, t.F1.F3, t.F1.F4, t.F2, ap.Pos())
		}
	})
}

// adtSeqOf is `semiSeparated(p).braces.map(PAdtSeq.apply _)`.
func adtSeqOf[T PNode](b *FastParserBase, p fastparse.P[T]) fastparse.P[PosFunc[*PAdtSeq[T]]] {
	return fastparse.Map(b.braces(b.SemiSeparated(p)), func(seq *PGrouped[*PDelimited[T, *ND[rt.Option[*PReserved]]]]) PosFunc[*PAdtSeq[T]] {
		return func(pos Pos) *PAdtSeq[T] { return NewPAdtSeq(seq, pos) }
	})
}

func (x *AdtPlugin) AdtDerivesDecl() fastparse.P[*PAdtDeriving] {
	b := x.fp.Base()
	return b.posRule("adtDerivesDecl", func() fastparse.P[PosFunc[*PAdtDeriving]] {
		return fastparse.Map(fastparse.Seq2(fastparse.Def("adtDerivesDecl", func() fastparse.P[*PReserved] { return b.reservedKw(PDerivesKeyword) }), b.pos(adtSeqOf(b, x.AdtDerivingDeclBody()))), func(t rt.Tuple2[*PReserved, *PAdtSeq[*PAdtDerivingInfo]]) PosFunc[*PAdtDeriving] {
			return func(pos Pos) *PAdtDeriving { return NewPAdtDeriving(t.F1, t.F2, pos) }
		})
	})
}

func (x *AdtPlugin) AdtWithout() fastparse.P[*PAdtWithout] {
	b := x.fp.Base()
	return b.posRule("adtWithout", func() fastparse.P[PosFunc[*PAdtWithout]] {
		return fastparse.Map(fastparse.Seq2(fastparse.Def("adtWithout", func() fastparse.P[*PReserved] { return b.reservedKw(PWithoutKeyword) }), b.commaDelimited(b.Idnref[*PAdtFieldDecl](), 1)), func(t rt.Tuple2[*PReserved, *PDelimited[*PIdnRef, *PReserved]]) PosFunc[*PAdtWithout] {
			return func(pos Pos) *PAdtWithout { return NewPAdtWithout(t.F1, t.F2, pos) }
		})
	})
}

func (x *AdtPlugin) AdtDerivingDeclBody() fastparse.P[*PAdtDerivingInfo] {
	b := x.fp.Base()
	return b.posRule("adtDerivingDeclBody", func() fastparse.P[PosFunc[*PAdtDerivingInfo]] {
		body := fastparse.Seq2NW(fastparse.Seq2NW(b.Idndef(), fastparse.Opt(fpLw(b.brackets(b.Typ())))), fastparse.Opt(fpLw(x.AdtWithout())))
		return fastparse.Map(body, func(t rt.Tuple2[rt.Tuple2[*PIdnDef, rt.Option[*PGrouped[PType]]], rt.Option[*PAdtWithout]]) PosFunc[*PAdtDerivingInfo] {
			return func(pos Pos) *PAdtDerivingInfo { return NewPAdtDerivingInfo(t.F1.F1, t.F1.F2, t.F2, pos) }
		})
	})
}

func (x *AdtPlugin) AdtConstructorDecls() fastparse.P[*PAdtSeq[*PAdtConstructor]] {
	b := x.fp.Base()
	return b.posRule("adtConstructorDecls", func() fastparse.P[PosFunc[*PAdtSeq[*PAdtConstructor]]] {
		return adtSeqOf(b, x.AdtConstructorDecl())
	})
}

func (x *AdtPlugin) AdtConstructorDecl() fastparse.P[*PAdtConstructor] {
	b := x.fp.Base()
	return b.posRule("adtConstructorDecl", func() fastparse.P[PosFunc[*PAdtConstructor]] {
		args := b.ArgList(fastparse.Map(b.IdnTypeBinding(), PAdtFieldDeclObj.Apply))
		return fastparse.Map(fpSeq3(fastparse.Rep(b.Annotation()), b.Idndef(), args), func(t rt.Tuple3[[]*PAnnotation, *PIdnDef, *PGrouped[*PDelimited[*PAdtFieldDecl, *PReserved]]]) PosFunc[*PAdtConstructor] {
			return func(pos Pos) *PAdtConstructor { return NewPAdtConstructor(t.F1, t.F2, t.F3, pos) }
		})
	})
}

// BeforeResolve is override def beforeResolve(input: PProgram): PProgram.
func (x *AdtPlugin) BeforeResolve(input *PProgram) *PProgram {
	if x.deactivated() {
		return input
	}
	// If the program does not declare any ADTs, there is nothing to rewrite
	var adts []*PAdt
	for _, e := range input.Extensions() {
		if a, ok := e.(*PAdt); ok {
			adts = append(adts, a)
		}
	}
	if len(adts) == 0 {
		return input
	}
	// Syntax of adt types, adt constructor calls and destructor calls can not be distinguished from ordinary
	// viper syntax, hence we need the following transforming step before resolving.
	declaredAdtNames := rt.SetFromSeq(rt.Map1(adts, func(a *PAdt) string { return a.Idndef().Name() }))
	constructors := rt.FlatMap(adts, func(a *PAdt) []*PAdtConstructor { return a.Constructors() })
	declaredConstructorNames := rt.Map1(constructors, func(c *PAdtConstructor) *PIdnDef { return c.Idndef() })
	declaredConstructorArgsNames := rt.SetFromSeq(rt.FlatMap(constructors, func(c *PAdtConstructor) []string {
		return rt.Map1(c.FieldDecls(), func(f *PAdtFieldDecl) string { return f.Idndef().Name() })
	}))
	isConstructor := func(name string) bool {
		return rt.Exists(declaredConstructorNames, func(d *PIdnDef) bool { return d.Name() == name })
	}
	isDiscriminator := func(name string) bool {
		return rt.Exists(declaredConstructorNames, func(d *PIdnDef) bool { return "is"+d.Name() == name })
	}
	// adtFieldTarget is the pattern PAssign(PDelimited(fieldAcc: PFieldAccess), _, _) with the guard on fieldAcc's name.
	adtFieldTarget := func(pfa *PAssign) (*PFieldAccess, bool) {
		if pfa.Targets().Length() != 1 {
			return nil, false
		}
		fieldAcc, ok := pfa.Targets().Head().(*PFieldAccess)
		if !ok || !(declaredConstructorArgsNames.Contains(fieldAcc.Idnref().Name()) || isDiscriminator(fieldAcc.Idnref().Name())) {
			return nil, false
		}
		return fieldAcc, true
	}

	var transformStrategy func(input PNode) PNode
	transformStrategy = func(input PNode) PNode {
		return StrategyBuilder.Slim[PNode](func(n PNode) (PNode, bool) {
			switch p := n.(type) {
			case *PAdt:
				// If derives import is missing deriving info is ignored
				if !x.derivesImported {
					return NewPAdt(p.Annotations(), p.Adt(), p.Idndef(), p.TypVars(), p.C(), rt.None[*PAdtDeriving](), p.Pos()), true
				}
			case *PDomainType:
				if declaredAdtNames.Contains(p.Domain().Name()) {
					return NewPAdtType(PIdnRef_Retype[*PAdt](p.Domain()), p.Args(), p.Pos()), true
				}
			case *PCall:
				if isConstructor(p.CallableIdnref().Name()) {
					return NewPConstructorCall(PIdnRef_Retype[*PAdtConstructor](p.CallableIdnref()), p.CallArgs(), p.TypeAnnotated(), p.Pos()), true
				}
			case *PAssign:
				// A destructor call or discriminator call might be parsed as left-hand side of a field assignment, which is illegal. Hence in this case
				// we simply treat the calls as an ordinary field access, which results in an identifier not found error.
				if fieldAcc, ok := adtFieldTarget(p); ok {
					target := NewPFieldAccess(transformStrategy(fieldAcc.Rcv()).(PExp), fieldAcc.Dot(), fieldAcc.FieldIdnref(), fieldAcc.Pos())
					return NewPAssign(p.Targets().Update([]PAssignTarget{target}), p.Op(), transformStrategy(p.Rhs()).(PExp), p.Pos()), true
				}
			case *PFieldAccess:
				idnuse := p.FieldIdnref()
				if declaredConstructorArgsNames.Contains(idnuse.Name()) {
					return NewPDestructorCall(p.Rcv(), NewPReserved(PDiscDot, p.Dot().Pos()), PIdnRef_Retype[*PAdtFieldDecl](idnuse), p.Pos()), true
				}
				noFieldDecl := rt.Forall(idnuse.Decls(), func(d PDeclarationInner) bool { _, isField := d.(*PFieldDecl); return !isField })
				if noFieldDecl && isDiscriminator(idnuse.Name()) {
					start, end := idnuse.Pos().F1, idnuse.Pos().F2
					middlePos := start.DeltaColumn(2)
					return NewPDiscriminatorCall(p.Rcv(), NewPReserved(PDiscDot, p.Dot().Pos()), NewPReserved(PIsKeyword, rt.T2[Position, Position](start, middlePos)),
						NewPIdnRef[*PAdtConstructor](strings.TrimPrefix(idnuse.Name(), "is"), rt.T2[Position, Position](middlePos, end)), p.Pos()), true
				}
			}
			return nil, false
		}, Traverse.TopDown()).RecurseFunc(func(n PNode) ([]any, bool) {
			// Stop the recursion if a destructor call or discriminator call is parsed as left-hand side of a field assignment
			if p, ok := n.(*PAssign); ok {
				if _, ok := adtFieldTarget(p); ok {
					return []any{}, true
				}
			}
			return rt.Filter(n.Children(), func(c any) bool { return c != nil }), true
		}).Execute(input)
	}

	return transformStrategy(input).(*PProgram)
}

// BeforeVerify is override def beforeVerify(input: Program): Program.
func (x *AdtPlugin) BeforeVerify(input *Program) *Program {
	if x.deactivated() {
		return input
	}
	// If the program does not declare any ADTs, there is nothing to encode
	if !rt.Exists(input.Extensions(), func(e ExtensionMember) bool { _, ok := e.(*Adt); return ok }) {
		return input
	}
	return NewAdtEncoder(input).Encode(x.isTerminationPluginActive())
}
