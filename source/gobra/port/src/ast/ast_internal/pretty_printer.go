// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/ast/internal/PrettyPrinter.scala (840 lines, read in full).
//
// Translation notes:
//   - Scala `trait PrettyPrinter` -> Go interface PrettyPrinter. The Scala overloads
//     format(node: Node) and format(typ: Type) become FormatNode and FormatType.
//   - Scala `class DefaultPrettyPrinter` / `class ShortPrettyPrinter extends DefaultPrettyPrinter`
//     overrides virtual methods (showFunction, showStmt, ...). Go has no virtual dispatch
//     through embedding, so every overridable method is a dispatcher that calls through the
//     printer's `impl` interface. The default bodies are the unexported `default*` methods; the
//     short printer's overrides call them for `super` cases.
//   - Bind Kiama Doc primitives to sourcebase package functions and Gobra's
//     existing PrettyPrinterCombinators for block and spec. This printer's Scala
//     default width is 80 and indent is 2, distinct from the generic Kiama defaults.
//   - The sourcebase position-aware break and zero-width observer carry the
//     original Kiama traversal position, not a displayed column or output offset.
//   - Scala opt(x)(f), parens, braces, and angles are adapted without changing layout.
//   - Scala overloaded node-variant objects not yet present in the Go port are bound by the names the
//     Scala companions would produce (AccessibleAddress, AccessibleExprAccess, AccessiblePredExpr,
//     AssigneeVar, AssigneePointer, AssigneeField, AssigneeIndex, ParameterIn, ParameterOut,
//     GlobalConstVal, MatchBindVar). PROVISIONAL: the Go types must be ported with these names.
//   - Scala `BinaryExpr(left, op, right, _)` pattern is matched through binaryExprParts, using the
//     existing BinaryExpr accessor interface to preserve all four extractor evaluations.
//   - Scala `ps: Option[T]` (measure, body, label, default, bufferSizeArg) become (ok bool, value) at call sites.
//   - StringLit uses the existing GoString.Quoted byte-for-byte canonical quoting.
//   - Scala `Map[BigInt, T]` element maps use retained source Map values; `Vector[(K, V)]` tuples map to
//     []struct{F0, F1} as used by the ported structs in program.go.
package internal

import (
	"sort"
	"strconv"

	"gobra-direct/ast/printing"
	sb "gobra-direct/frontend/sourcebase"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/util"
	vpr "gobra-direct/viper/silver"
)

// PrettyPrinter is the Go port of trait PrettyPrinter.
type PrettyPrinter interface {
	FormatNode(node Node) string
	FormatType(typ Type) string
}

// Verifier.noInfo refers to an internal node, which package reporting cannot construct.
func init() { reporting.BindNoInfoNode(NewLabelProxy("unknown", reporting.ParserInternalSingleton)) }

// prettyImpl is the set of virtually-dispatched printing methods (Scala overridable defs).
type prettyImpl interface {
	showFunction(f *Function) sb.Doc
	showPureFunction(f *PureFunction) sb.Doc
	showMethod(m *Method) sb.Doc
	showPureMethod(m *PureMethod) sb.Doc
	showFPredicate(p *FPredicate) sb.Doc
	showMPredicate(p *MPredicate) sb.Doc
	showStmt(s Stmt) sb.Doc
}

const (
	internalPrettyWidth  = 80
	internalPrettyIndent = 2
)

type internalPrinterCombinators struct{}

func (internalPrinterCombinators) EmptyDoc() sb.Doc          { return sb.EmptyDoc() }
func (internalPrinterCombinators) Line() sb.Doc              { return line() }
func (internalPrinterCombinators) Concat(a, b sb.Doc) sb.Doc { return cat(a, b) }
func (internalPrinterCombinators) Nest(d sb.Doc) sb.Doc      { return nest(d) }
func (internalPrinterCombinators) Braces(d sb.Doc) sb.Doc    { return braces(d) }

var internalCombinators = printing.PrettyPrinterCombinators[sb.Doc]{Self: internalPrinterCombinators{}}

func txt(s string) sb.Doc                 { return sb.Text(s) }
func cat(a, b sb.Doc) sb.Doc              { return a.Concat(b) }
func sp(a, b sb.Doc) sb.Doc               { return a.Append(b) }
func ssep(ds []sb.Doc, sep sb.Doc) sb.Doc { return sb.Ssep(ds, sep) }
func hcat(ds []sb.Doc) sb.Doc             { return sb.Hcat(ds) }
func block(d sb.Doc) sb.Doc               { return internalCombinators.Block(d) }
func spec(d sb.Doc) sb.Doc                { return internalCombinators.Spec(d) }
func brackets(d sb.Doc) sb.Doc            { return sb.Brackets(d) }
func nest(d sb.Doc) sb.Doc                { return sb.Nest(d, internalPrettyIndent) }
func emptyDoc() sb.Doc                    { return sb.EmptyDoc() }
func line() sb.Doc                        { return sb.LineWithIndentPositionFix(" ") }
func parens(d sb.Doc) sb.Doc              { return sb.Parens(d) }
func braces(d sb.Doc) sb.Doc              { return sb.Braces(d) }
func angles(d sb.Doc) sb.Doc              { return sb.Angles(d) }
func comma() sb.Doc                       { return txt(",") }
func colon() sb.Doc                       { return txt(":") }
func dot() sb.Doc                         { return txt(".") }
func space() sb.Doc                       { return txt(" ") }
func text(s string) sb.Doc                { return txt(s) }

// optOf is the Go form of Scala opt(x)(f): f applied when present, emptyDoc otherwise.
func optOf[T any](ok bool, v T, f func(T) sb.Doc) sb.Doc {
	if !ok {
		return emptyDoc()
	}
	return f(v)
}

// binaryExprParts mirrors BinaryExpr.unapply: its sealed 36 cases are all represented by
// the existing BinaryExpr interface. Evaluate typ even though the printer discards it,
// as Scala's extractor constructs the entire (left, operator, right, typ) tuple.
func binaryExprParts(e Expr) (Expr, string, Expr, bool) {
	x, ok := e.(BinaryExpr)
	if !ok {
		return nil, "", nil, false
	}
	left := x.GetLeft()
	operator := x.GetOperator()
	right := x.GetRight()
	_ = x.GetTyp()
	return left, operator, right, true
}

// positionPair is the Go form of the Scala tuple (PPosition, PPosition) stored per Gobra position.
type positionPair struct {
	viper sb.PPosition
	width int
}

// DefaultPrettyPrinter is the Go port of class DefaultPrettyPrinter.
type DefaultPrettyPrinter struct {
	impl prettyImpl

	// positionStore maps a Gobra (Viper) source position to the layout positions it was printed at.
	positionStore *sourceLayoutPositionStore
}

// ShortPrettyPrinter is the Go port of class ShortPrettyPrinter extends DefaultPrettyPrinter.
type ShortPrettyPrinter struct {
	*DefaultPrettyPrinter
}

// NewDefaultPrettyPrinter constructs the default printer (Scala `new DefaultPrettyPrinter`).
func NewDefaultPrettyPrinter() *DefaultPrettyPrinter {
	p := &DefaultPrettyPrinter{positionStore: newSourceLayoutPositionStore()}
	p.impl = defaultImpl{p}
	return p
}

// NewShortPrettyPrinter constructs the short printer (Scala `new ShortPrettyPrinter`).
func NewShortPrettyPrinter() *ShortPrettyPrinter {
	d := NewDefaultPrettyPrinter()
	s := &ShortPrettyPrinter{DefaultPrettyPrinter: d}
	d.impl = shortImpl{s}
	return s
}

// defaultImpl forwards the overridable methods to the default bodies.
type defaultImpl struct{ p *DefaultPrettyPrinter }

func (i defaultImpl) showFunction(f *Function) sb.Doc         { return i.p.defaultShowFunction(f) }
func (i defaultImpl) showPureFunction(f *PureFunction) sb.Doc { return i.p.defaultShowPureFunction(f) }
func (i defaultImpl) showMethod(m *Method) sb.Doc             { return i.p.defaultShowMethod(m) }
func (i defaultImpl) showPureMethod(m *PureMethod) sb.Doc     { return i.p.defaultShowPureMethod(m) }
func (i defaultImpl) showFPredicate(p *FPredicate) sb.Doc     { return i.p.defaultShowFPredicate(p) }
func (i defaultImpl) showMPredicate(p *MPredicate) sb.Doc     { return i.p.defaultShowMPredicate(p) }
func (i defaultImpl) showStmt(s Stmt) sb.Doc                  { return i.p.defaultShowStmt(s) }

// shortImpl is the override set of ShortPrettyPrinter; anything not overridden falls back to the default.
type shortImpl struct{ s *ShortPrettyPrinter }

func (i shortImpl) showFunction(f *Function) sb.Doc         { return i.s.shortShowFunction(f) }
func (i shortImpl) showPureFunction(f *PureFunction) sb.Doc { return i.s.shortShowPureFunction(f) }
func (i shortImpl) showMethod(m *Method) sb.Doc             { return i.s.shortShowMethod(m) }
func (i shortImpl) showPureMethod(m *PureMethod) sb.Doc     { return i.s.shortShowPureMethod(m) }
func (i shortImpl) showFPredicate(p *FPredicate) sb.Doc     { return i.s.shortShowFPredicate(p) }
func (i shortImpl) showMPredicate(p *MPredicate) sb.Doc     { return i.s.shortShowMPredicate(p) }
func (i shortImpl) showStmt(s Stmt) sb.Doc                  { return i.s.shortShowStmt(s) }

// FormatNode is the Go port of override def format(node: Node): String.
func (p *DefaultPrettyPrinter) FormatNode(node Node) string {
	p.positionStore.Clear()
	return sb.LayoutDoc(p.show(node), internalPrettyWidth)
}

// FormatType is the Go port of override def format(typ: Type): String.
func (p *DefaultPrettyPrinter) FormatType(typ Type) string {
	p.positionStore.Clear()
	return sb.LayoutDoc(p.showType(typ), internalPrettyWidth)
}

// FormatNode mirrors ShortPrettyPrinter's override, which does not clear the position store.
func (s *ShortPrettyPrinter) FormatNode(node Node) string {
	return sb.LayoutDoc(s.show(node), internalPrettyWidth)
}

// addPosition is the Go port of def addPosition(gobraPos, viperPos).
func (p *DefaultPrettyPrinter) addPosition(gobraPos *vpr.SourcePosition, viperPos positionPair) {
    p.positionStore.Add(gobraPos,viperPos)
}

// updatePositionStore records the traversal position of a sourced node
// in the same (position, 1) form as Scala's ViperPosition.
func (p *DefaultPrettyPrinter) updatePositionStore(n Node, d sb.Doc) sb.Doc {
    origin,ok:=n.GetInfo().Origin()
    if !ok{return d}
    // Source origin.pos is evaluated inside the layout continuation,
    // not when the Doc is first assembled.
    return cat(sb.ObserveDocPosition(func(pos sb.PPosition){
        p.addPosition(origin.Position(),positionPair{viper:pos,width:1})
    }),d)
}

// show is the Go port of def show(n: Node): Doc.
func (p *DefaultPrettyPrinter) show(n Node) sb.Doc {
	switch x := n.(type) {
	case *Program:
		return p.showProgram(x)
	case Member:
		return p.showMember(x)
	case *Field:
		return p.showField(x)
	case *ClosureSpec:
		return p.showClosureSpec(x)
	case *DomainFunc:
		return p.showDomainFunc(x)
	case *DomainAxiom:
		return p.showDomainAxiom(x)
	case Stmt:
		return p.showStmt(x)
	case Assignee:
		return p.showAssignee(x)
	case Assertion:
		return p.showAss(x)
	case Accessible:
		return p.showAcc(x)
	case PredicateAccess:
		return p.showPredicateAcc(x)
	case Expr:
		return p.showExpr(x)
	case Addressable:
		return p.showAddressable(x)
	case Proxy:
		return p.showProxy(x)
	}
	panic("show: unhandled node")
}

// ---- program / members ----

func (p *DefaultPrettyPrinter) showProgram(pr *Program) sb.Doc {
	return cat(p.updatePositionStore(pr, emptyDoc()),
		cat(ssep(mapSlice(pr.Types, p.showTopType), cat(line(), line())),
			ssep(mapSlice(pr.Members, p.showMember), cat(line(), line()))))
}

func (p *DefaultPrettyPrinter) showTopType(t TopType) sb.Doc {
	if d, ok := t.(*DefinedT); ok {
		return p.showTypeDecl(d)
	}
	return emptyDoc()
}

func (p *DefaultPrettyPrinter) showMember(m Member) sb.Doc {
	position := p.updatePositionStore(m, emptyDoc())
	var body sb.Doc
	switch x := m.(type) {
	case *Method:
		body = p.impl.showMethod(x)
	case *PureMethod:
		body = p.impl.showPureMethod(x)
	case *Function:
		body = p.impl.showFunction(x)
	case *PureFunction:
		body = p.impl.showPureFunction(x)
	case *FPredicate:
		body = p.impl.showFPredicate(x)
	case *MPredicate:
		body = p.impl.showMPredicate(x)
	case *DomainDefinition:
		body = p.showDomainDefinition(x)
	case *MethodSubtypeProof:
		body = p.defaultShowMethodSubtypeProof(x)
	case *PureMethodSubtypeProof:
		body = p.defaultShowPureMethodSubtypeProof(x)
	case *GlobalConstDecl:
		body = p.showGlobalConstDecl(x)
	case *GlobalVarDecl:
		body = p.showGlobalVarDecl(x)
	case BuiltInMember:
		body = p.showBuiltInMember(x)
	case *AdtDefinition:
		body = p.showAdtDefinition(x)
	default:
		panic("showMember: unhandled member")
	}
	return cat(position, body)
}

func (p *DefaultPrettyPrinter) showTerminationMeasure(measure TerminationMeasure) sb.Doc {
	showCond := func(cond ExprOpt) sb.Doc {
		return optOf(cond.Defined, cond.Value, func(e Expr) sb.Doc { return sp(txt("if"), p.showExpr(e)) })
	}
	switch m := measure.(type) {
	case WildcardMeasure:
		return sp(txt("_"), showCond(m.CondOpt()))
	case TupleTerminationMeasure:
		return sp(hcat(mapSlice(m.TupleExprs(), p.show)), showCond(m.CondOpt()))
	}
	panic("showTerminationMeasure: unhandled measure")
}

func (p *DefaultPrettyPrinter) defaultShowFunction(f *Function) sb.Doc {
	header := sp(cat(sp(txt("func"), txt(f.Name.Name)), parens(p.showFormalArgList(f.Args))), parens(showVarDeclList(p, f.Results)))
	return cat(cat(header, spec(p.showSpec(f.Pres, f.Posts, f.TerminationMeasures, f.BackendAnnotations))),
		optOf[Stmt](f.Body != nil, f.Body, func(b Stmt) sb.Doc { return block(p.showStmt(b)) }))
}

func (p *DefaultPrettyPrinter) defaultShowPureFunction(f *PureFunction) sb.Doc {
	prefix := txt("pure func")
	if f.IsOpaque {
		prefix = cat(txt("opaque "), txt("pure func"))
	}
	header := sp(cat(sp(prefix, txt(f.Name.Name)), parens(p.showFormalArgList(f.Args))), parens(showVarDeclList(p, f.Results)))
	return cat(cat(header, spec(p.showSpec(f.Pres, f.Posts, f.TerminationMeasures, f.BackendAnnotations))),
		optOf(f.Body.Defined, f.Body.Value, func(b Expr) sb.Doc { return block(sp(txt("return"), p.showExpr(b))) }))
}

func (p *DefaultPrettyPrinter) defaultShowMethod(m *Method) sb.Doc {
	header := sp(cat(sp(sp(txt("func"), parens(p.showVarDecl(m.Receiver))), txt(m.Name.Name)), parens(p.showFormalArgList(m.Args))), parens(showVarDeclList(p, m.Results)))
	return cat(cat(header, spec(p.showSpec(m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations))),
		optOf[Stmt](m.Body != nil, m.Body, func(b Stmt) sb.Doc { return block(p.showStmt(b)) }))
}

func (p *DefaultPrettyPrinter) defaultShowPureMethod(m *PureMethod) sb.Doc {
	prefix := txt("pure func")
	if m.IsOpaque {
		prefix = cat(txt("opaque "), txt("pure func"))
	}
	header := sp(cat(sp(sp(prefix, parens(p.showVarDecl(m.Receiver))), txt(m.Name.Name)), parens(p.showFormalArgList(m.Args))), parens(showVarDeclList(p, m.Results)))
	return cat(cat(header, spec(p.showSpec(m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations))),
		optOf(m.Body.Defined, m.Body.Value, func(b Expr) sb.Doc { return block(sp(txt("return"), p.showExpr(b))) }))
}

func (p *DefaultPrettyPrinter) defaultShowMethodSubtypeProof(m *MethodSubtypeProof) sb.Doc {
	header := sp(cat(sp(sp(sp(txt("proof"), parens(p.showType(m.SuperT))), parens(p.showVarDecl(m.Receiver))), txt(m.SubProxy.Name)), parens(p.showFormalArgList(m.Args))), parens(showVarDeclList(p, m.Results)))
	return cat(header, optOf[Stmt](m.Body != nil, m.Body, func(b Stmt) sb.Doc { return block(p.showStmt(b)) }))
}

func (p *DefaultPrettyPrinter) defaultShowPureMethodSubtypeProof(m *PureMethodSubtypeProof) sb.Doc {
	header := sp(cat(sp(sp(sp(sp(txt("proof"), parens(p.showType(m.SuperT))), txt("pure")), parens(p.showVarDecl(m.Receiver))), txt(m.SubProxy.Name)), parens(p.showFormalArgList(m.Args))), parens(showVarDeclList(p, m.Results)))
	return cat(header, optOf(m.Body.Defined, m.Body.Value, func(b Expr) sb.Doc { return block(sp(txt("return"), p.showExpr(b))) }))
}

func (p *DefaultPrettyPrinter) defaultShowFPredicate(pr *FPredicate) sb.Doc {
	header := cat(sp(txt("pred"), txt(pr.Name.Name)), parens(p.showFormalArgList(pr.Args)))
	return cat(header, optOf(pr.Body.Defined, pr.Body.Value, func(b Assertion) sb.Doc { return block(p.showAss(b)) }))
}

func (p *DefaultPrettyPrinter) defaultShowMPredicate(pr *MPredicate) sb.Doc {
	header := cat(sp(sp(txt("pred"), parens(p.showVarDecl(pr.Receiver))), txt(pr.Name.Name)), parens(p.showFormalArgList(pr.Args)))
	return cat(header, optOf(pr.Body.Defined, pr.Body.Value, func(b Assertion) sb.Doc { return block(p.showAss(b)) }))
}

func (p *DefaultPrettyPrinter) showGlobalConstDecl(g *GlobalConstDecl) sb.Doc {
	return sp(sp(sp(txt("const"), p.showVarDecl(g.Left)), txt("=")), p.showLit(g.Right))
}

func (p *DefaultPrettyPrinter) showGlobalVarDecl(d *GlobalVarDecl) sb.Doc {
	return sp(sp(txt("var"), showVarDeclList(p, d.Left)), block(p.showStmtList(d.DeclStmts)))
}

// showBuiltInMember binds the Scala BuiltInMember cases; it synthesises receiver and argument
// parameters named recv/argN exactly as the Scala source does.
func (p *DefaultPrettyPrinter) showBuiltInMember(m BuiltInMember) sb.Doc {
	makeRecv := func(receiverT Type) *ParameterIn {
		return NewParameterIn("recv", receiverT, m.GetInfo())
	}
	argTypes := m.GetArgsT()
	args := make([]*ParameterIn, 0, len(argTypes))
	for idx, argT := range argTypes {
		args = append(args, NewParameterIn("arg"+strconv.Itoa(idx), argT, m.GetInfo()))
	}
	switch x := m.(type) {
	case *BuiltInMethod:
		pure := emptyDoc()
		if x.Tag.IsPure() {
			pure = cat(txt("pure"), space())
		}
		return cat(sp(sp(cat(pure, txt("func")), parens(p.showVarDecl(makeRecv(x.ReceiverT)))), txt(x.Name.Name)), parens(p.showFormalArgList(args)))
	case *BuiltInFunction:
		pure := emptyDoc()
		if x.Tag.IsPure() {
			pure = cat(txt("pure"), space())
		}
		return sp(cat(pure, txt("func")), cat(txt(x.Name.Name), parens(p.showFormalArgList(args))))
	case *BuiltInFPredicate:
		return sp(txt("pred"), cat(txt(x.Name.Name), parens(p.showFormalArgList(args))))
	case *BuiltInMPredicate:
		return sp(sp(txt("pred"), parens(p.showVarDecl(makeRecv(x.ReceiverT)))), cat(txt(x.Name.Name), parens(p.showFormalArgList(args))))
	}
	panic("showBuiltInMember: unhandled built-in member")
}

func (p *DefaultPrettyPrinter) showField(f *Field) sb.Doc {
	return cat(p.updatePositionStore(f, emptyDoc()), sp(cat(cat(txt("field"), txt(f.Name)), colon()), p.showType(f.Typ)))
}

// showSpec is the shared body of the spec(...) combinator used by functions and methods.
func (p *DefaultPrettyPrinter) showSpec(pres []Assertion, posts []Assertion, measures []TerminationMeasure, annotations []*util.BackendAnnotation) sb.Doc {
	return cat(cat(p.showPreconditions(pres), p.showPostconditions(posts)),
		cat(p.showTerminationMeasures(measures), p.showBackendAnnotations(annotations)))
}

func (p *DefaultPrettyPrinter) showBackendAnnotations(annotations []*util.BackendAnnotation) sb.Doc {
	return cat(cat(txt("#backend"), brackets(showList(annotations, p.showBackendAnnotation))), line())
}

func (p *DefaultPrettyPrinter) showBackendAnnotation(a *util.BackendAnnotation) sb.Doc {
	return cat(txt(a.Key()), parens(showList(a.Values(), func(d string) sb.Doc { return txt(d) })))
}

func (p *DefaultPrettyPrinter) showClosureSpec(s *ClosureSpec) sb.Doc {
	proxy := p.showProxy(s.Func)
	entries := make([]sb.Doc, 0, s.Params.Len())
	for _, entry := range s.Params.SourceEntries() {
		entries = append(entries, cat(cat(txt(strconv.Itoa(int(entry.Index))), colon()), p.showExpr(entry.Value)))
	}
	return cat(proxy, braces(ssep(entries, cat(comma(), space()))))
}

func (p *DefaultPrettyPrinter) showDomainDefinition(n *DomainDefinition) sb.Doc {
	return cat(p.updatePositionStore(n, emptyDoc()), sp(txt(n.Name), block(
		cat(ssep(mapSlice(n.Funcs, p.showDomainFunc), line()), ssep(mapSlice(n.Axioms, p.showDomainAxiom), line())))))
}

func (p *DefaultPrettyPrinter) showDomainFunc(f *DomainFunc) sb.Doc {
	return cat(p.updatePositionStore(f, emptyDoc()),
		sp(sp(txt("func"), cat(txt(f.Name.Name), parens(p.showFormalArgList(f.Args)))), parens(p.showVar(f.Results))))
}

func (p *DefaultPrettyPrinter) showDomainAxiom(ax *DomainAxiom) sb.Doc {
	return cat(p.updatePositionStore(ax, emptyDoc()), sp(txt("axiom"), block(p.showExpr(ax.Expr))))
}

func (p *DefaultPrettyPrinter) showAdtDefinition(n *AdtDefinition) sb.Doc {
	return cat(p.updatePositionStore(n, emptyDoc()), sp(txt(n.Name), block(ssep(mapSlice(n.Clauses, p.showAdtClause), line()))))
}

func (p *DefaultPrettyPrinter) showAdtClause(c *AdtClause) sb.Doc {
	return cat(p.updatePositionStore(c, emptyDoc()), sp(txt(c.Name.Name), block(ssep(mapSlice(c.Args, p.showField), line()))))
}

func (p *DefaultPrettyPrinter) showTypeDecl(t *DefinedT) sb.Doc {
	return cat(sp(sp(txt("type"), txt(t.Name)), txt("...")), line())
}

func (p *DefaultPrettyPrinter) showPreconditions(list []Assertion) sb.Doc {
	return hcat(mapSlice(list, func(a Assertion) sb.Doc { return cat(cat(txt("requires "), p.showAss(a)), line()) }))
}

func (p *DefaultPrettyPrinter) showPostconditions(list []Assertion) sb.Doc {
	return hcat(mapSlice(list, func(a Assertion) sb.Doc { return cat(cat(txt("ensures "), p.showAss(a)), line()) }))
}

func (p *DefaultPrettyPrinter) showTerminationMeasures(list []TerminationMeasure) sb.Doc {
	return hcat(mapSlice(list, func(m TerminationMeasure) sb.Doc {
		return cat(cat(txt("decreases "), p.showTerminationMeasure(m)), line())
	}))
}

func (p *DefaultPrettyPrinter) showCaptured(captured []struct {
	F0 Expr
	F1 *ParameterIn
}) sb.Doc {
	return angles(showList(captured, func(c struct {
		F0 Expr
		F1 *ParameterIn
	}) sb.Doc { return sp(sp(p.showVar(c.F1), txt(":=")), p.showExpr(c.F0)) }))
}

func (p *DefaultPrettyPrinter) showFormalArgList(list []*ParameterIn) sb.Doc {
	return showVarDeclList(p, list)
}

// ---- statements ----

// showStmt is the dispatcher: Scala overridable showStmt goes through the printer's impl.
func (p *DefaultPrettyPrinter) showStmt(s Stmt) sb.Doc { return p.impl.showStmt(s) }

func (p *DefaultPrettyPrinter) defaultShowStmt(s Stmt) sb.Doc {
	return cat(p.updatePositionStore(s, emptyDoc()), p.stmtBody(s))
}

// stmtBody is the Scala match body of showStmt, shared by the default and the short printers.
func (p *DefaultPrettyPrinter) stmtBody(s Stmt) sb.Doc {
	switch x := s.(type) {
	case *MethodBody:
		return cat(cat(sp(txt("decl"), p.showBlockDeclList(x.Decls)), line()),
			cat(p.showStmtList(x.Seqn.Stmts), cat(line(), p.showStmtList(x.Postprocessing))))
	case *MethodBodySeqn:
		return p.showStmtList(x.Stmts)
	case *Block:
		return cat(cat(sp(txt("decl"), p.showBlockDeclList(x.Decls)), line()), p.showStmtList(x.Stmts))
	case *Seqn:
		return ssep(mapSlice(x.Stmts, p.showStmt), line())
	case *Label:
		return p.showProxy(x.Id)
	case *If:
		return sp(sp(sp(cat(txt("if"), parens(p.showExpr(x.Cond))), block(p.showStmt(x.Thn))), txt("else")), block(p.showStmt(x.Els)))
	case *While:
		return cat(cat(cat(cat(txt("while"), parens(p.showExpr(x.Cond))), line()),
			hcat(mapSlice(x.Invs, func(a Assertion) sb.Doc { return cat(cat(txt("invariant "), p.showAss(a)), line()) }))),
			cat(optOf(x.TerminationMeasure.Defined, x.TerminationMeasure.Value, func(m TerminationMeasure) sb.Doc {
				return cat(cat(txt("decreases"), p.showTerminationMeasure(m)), line())
			}), block(p.showStmt(x.Body))))
	case *New:
		return sp(sp(p.showVar(x.Target), txt("=")), cat(txt("new"), parens(p.showExpr(x.Expr))))
	case *NewSliceLit:
		typP := p.showType(x.MemberType)
		exprsP := braces(cat(space(), cat(p.showIndexedExprMap(x.Elems), optOf(x.Elems.Len() > 0, space(), func(d sb.Doc) sb.Doc { return d }))))
		return sp(sp(p.showVar(x.Target), txt("=")), cat(txt("new"), parens(sp(cat(brackets(emptyDoc()), typP), exprsP))))
	case *NewMapLit:
		entriesDoc := showList(x.Entries, func(e struct{ F0, F1 Expr }) sb.Doc {
			return sp(cat(p.showExpr(e.F0), colon()), p.showExpr(e.F1))
		})
		return sp(sp(p.showVar(x.Target), txt("=")),
			cat(txt("new"), sp(p.showType(x.GetTyp()), braces(cat(cat(space(), entriesDoc), optOf(len(x.Entries) > 0, space(), func(d sb.Doc) sb.Doc { return d }))))))
	case *MakeSlice:
		return sp(sp(p.showVar(x.Target), txt("=")),
			cat(txt("make"), parens(sp(cat(p.showType(x.TypeParam), comma()), p.showExprList(append([]Expr{x.LenArg}, optionalExprs(x.CapArg)...))))))
	case *MakeChannel:
		return sp(sp(p.showVar(x.Target), txt("=")),
			cat(txt("make"), parens(cat(p.showType(x.TypeParam), optOf(x.BufferSizeArg.Defined, x.BufferSizeArg.Value, func(e Expr) sb.Doc { return sp(comma(), p.showExpr(e)) })))))
	case *MakeMap:
		return sp(sp(p.showVar(x.Target), txt("=")),
			cat(txt("make"), parens(cat(p.showType(x.TypeParam), optOf(x.InitialSpaceArg.Defined, x.InitialSpaceArg.Value, func(e Expr) sb.Doc { return sp(comma(), p.showExpr(e)) })))))
	case *EffectfulConversion:
		return sp(sp(p.showVar(x.Target), txt("=")), cat(p.showType(x.NewType), parens(p.showExpr(x.Expr))))
	case *SafeTypeAssertion:
		return cat(cat(sp(sp(sp(cat(p.showVar(x.ResTarget), comma()), p.showVar(x.SuccessTarget)), txt("=")), p.showExpr(x.Expr)), dot()), parens(p.showType(x.Typ)))
	case *Initialization:
		return sp(txt("init"), p.showVar(x.Left))
	case *SingleAss:
		return sp(sp(p.showAssignee(x.Left), txt("=")), p.showExpr(x.Right))
	case *FunctionCall:
		return cat(optOf(len(x.Targets) > 0, x.Targets, func(t []*LocalVar) sb.Doc { return cat(sp(p.showVarList(t), txt("=")), space()) }),
			cat(txt(x.Func.Name), parens(p.showExprList(x.Args))))
	case *MethodCall:
		return cat(optOf(len(x.Targets) > 0, x.Targets, func(t []*LocalVar) sb.Doc { return cat(sp(p.showVarList(t), txt("=")), space()) }),
			cat(cat(p.showExpr(x.Recv), txt(x.Meth.Name)), parens(p.showExprList(x.Args))))
	case *ClosureCall:
		return cat(optOf(len(x.Targets) > 0, x.Targets, func(t []*LocalVar) sb.Doc { return cat(sp(p.showVarList(t), txt("=")), space()) }),
			sp(cat(p.showExpr(x.Closure), parens(p.showExprList(x.Args))), sp(txt("as"), p.showClosureSpec(x.Spec))))
	case *SpecImplementationProof:
		return sp(sp(sp(txt("proof"), p.showExpr(x.Closure)), txt("implements")), sp(p.show(x.Spec), block(p.showStmt(x.Body))))
	case *GoFunctionCall:
		return sp(txt("go"), cat(txt(x.Func.Name), parens(p.showExprList(x.Args))))
	case *GoMethodCall:
		return sp(txt("go"), cat(cat(p.showExpr(x.Recv), txt(".")), cat(txt(x.Meth.Name), parens(p.showExprList(x.Args)))))
	case *GoClosureCall:
		return sp(txt("go"), sp(cat(p.showExpr(x.Closure), parens(p.showExprList(x.Args))), sp(txt("as"), p.showClosureSpec(x.Spec))))
	case *Defer:
		return sp(txt("defer"), p.showStmt(x.Stmt))
	case *Return:
		return txt("return")
	case *Assert:
		return sp(txt("assert"), p.showAss(x.Ass))
	case *AssertByProof:
		return sp(sp(sp(txt("assert"), p.showAss(x.Ass)), txt("by")), p.showStmt(x.Proof))
	case *AssertByContra:
		return sp(sp(sp(sp(txt("assert"), p.showAss(x.Ass)), txt("by")), txt("contra")), p.showStmt(x.Proof))
	case *Refute:
		return sp(txt("refute"), p.showAss(x.Ass))
	case *Assume:
		return sp(txt("assume"), p.showAss(x.Ass))
	case *Inhale:
		return sp(txt("inhale"), p.showAss(x.Ass))
	case *Exhale:
		return sp(txt("exhale"), p.showAss(x.Ass))
	case *AssignSuchThat:
		return sp(sp(sp(txt("var"), p.showVarDecl(x.V)), txt(":|")), p.showExpr(x.Cond))
	case *Fold:
		return sp(txt("fold"), p.showAss(x.Acc))
	case *Unfold:
		return sp(txt("unfold"), p.showAss(x.Acc))
	case *PackageWand:
		return sp(sp(txt("package"), p.showAss(x.Wand)), optOf(x.Block.Defined, x.Block.Value, p.showStmt))
	case *ApplyWand:
		return sp(txt("apply"), p.showAss(x.Wand))
	case *PatternMatchStmt:
		return sp(sp(txt("match"), p.showExpr(x.Exp)), block(ssep(mapSlice(x.Cases, p.showPatternMatchCaseStmt), line())))
	case *Send:
		return sp(sp(p.showExpr(x.Channel), txt("<-")), p.showExpr(x.Expr))
	case *SafeReceive:
		return sp(sp(sp(sp(cat(p.showVar(x.ResTarget), comma()), p.showVar(x.SuccessTarget)), txt("=")), txt("<-")), p.showExpr(x.Channel))
	case *SafeMapLookup:
		return sp(sp(sp(cat(p.showVar(x.ResTarget), comma()), p.showVar(x.SuccessTarget)), txt("=")), p.showExpr(x.MapLookup))
	case *PredExprFold:
		return cat(sp(txt("fold"), txt("acc")), parens(sp(cat(cat(p.showExpr(x.Base), parens(p.showExprList(x.Args))), comma()), p.showExpr(x.P))))
	case *PredExprUnfold:
		return cat(sp(txt("unfold"), txt("acc")), parens(sp(cat(cat(p.showExpr(x.Base), parens(p.showExprList(x.Args))), comma()), p.showExpr(x.P))))
	case *Outline:
		body := cat(spec(p.showSpec(x.Pres, x.Posts, x.TerminationMeasures, x.BackendAnnotations)), txt("outline"))
		if x.Trusted {
			return body
		}
		return cat(body, parens(cat(nest(cat(line(), p.showStmt(x.Body))), line())))
	case *Critical:
		return sp(sp(txt("critical"), p.showExpr(x.Inv)), parens(cat(nest(cat(line(), p.showStmt(x.Body))), line())))
	case *Continue:
		return sp(txt("continue"), optOf(x.Label != nil, x.Label, func(l *string) sb.Doc { return txt(*l) }))
	case *Break:
		return sp(txt("break"), optOf(x.Label != nil, x.Label, func(l *string) sb.Doc { return txt(*l) }))
	}
	panic("stmtBody: unhandled statement")
}

func (p *DefaultPrettyPrinter) showProxy(x Proxy) sb.Doc {
	return cat(p.updatePositionStore(x, emptyDoc()), txt(proxyName(x)))
}

// proxyName is the Go binding of Scala's per-Proxy `name` field (Name() accessor of the ported proxies).
func proxyName(x Proxy) string {
	switch px := x.(type) {
	case *FunctionProxy:
		return px.Name
	case *MethodProxy:
		return px.Name
	case *GlobalVarProxy:
		return px.Name
	case *DomainFuncProxy:
		return px.Name
	case *FPredicateProxy:
		return px.Name
	case *MPredicateProxy:
		return px.Name
	case *FunctionLitProxy:
		return px.Name
	case *AdtClauseProxy:
		return px.Name
	case *LabelProxy:
		return px.Name
	}
	panic("proxyName: unhandled proxy")
}

func (p *DefaultPrettyPrinter) showBlockDecl(x BlockDeclaration) sb.Doc {
	switch v := x.(type) {
	case *LocalVar:
		return cat(sp(cat(p.showVar(v), colon()), p.showType(v.Typ)), showAddressability(v.Typ.GetAddressability()))
	case *LabelProxy:
		return p.showProxy(v)
	}
	panic("showBlockDecl: unhandled declaration")
}

// showAddressability is the Go port of the Scala Addressability match ("@" shared, "°" exclusive).
func showAddressability(a theory.Addressability) sb.Doc {
	if a.IsShared() {
		return txt("@")
	}
	return txt("°")
}

func (p *DefaultPrettyPrinter) showStmtList(list []Stmt) sb.Doc {
	return ssep(mapSlice(list, p.showStmt), line())
}

func (p *DefaultPrettyPrinter) showVarList(list []*LocalVar) sb.Doc {
	return showList(list, func(v *LocalVar) sb.Doc { return p.showVar(v) })
}

func showVarDeclList[T Var](p *DefaultPrettyPrinter, list []T) sb.Doc {
	return showList(list, func(v T) sb.Doc { return p.showVarDecl(v) })
}

func (p *DefaultPrettyPrinter) showBlockDeclList(list []BlockDeclaration) sb.Doc {
	return showList(list, p.showBlockDecl)
}

func (p *DefaultPrettyPrinter) showAssigneeList(list []Assignee) sb.Doc {
	return showList(list, p.showAssignee)
}

func (p *DefaultPrettyPrinter) showExprList(list []Expr) sb.Doc {
	return showList(list, p.showExpr)
}

// Actual source Map iterator, with no index sorting fallback.
func (p *DefaultPrettyPrinter) showIndexedExprMap(m SourceIndexedExprMap) sb.Doc {
    return showList(m.SourceEntries(),func(entry SourceIndexedExprBinding)sb.Doc{
        return cat(cat(txt(entry.Index.String()),colon()),p.showExpr(entry.Value))
    })
}

func (p *DefaultPrettyPrinter) showAssignee(ass Assignee) sb.Doc {
	position := p.updatePositionStore(ass, emptyDoc())
	var body sb.Doc
	switch x := ass.(type) {
	case *AssigneeVar:
		body = p.showVar(x.Op)
	case *AssigneePointer:
		body = p.showExpr(x.Op)
	case *AssigneeField:
		body = p.showExpr(x.Op)
	case *AssigneeIndex:
		body = p.showExpr(x.Op)
	default:
		panic("showAssignee: unhandled assignee")
	}
	return cat(position, body)
}

func (p *DefaultPrettyPrinter) showPatternMatchCaseStmt(c *PatternMatchCaseStmt) sb.Doc {
	return sp(cat(sp(txt("case"), p.showMatchPattern(c.MExp)), colon()), nest(p.showStmt(c.Body)))
}

func (p *DefaultPrettyPrinter) showPatternMatchCaseExp(c *PatternMatchCaseExp) sb.Doc {
	return sp(cat(sp(txt("case"), p.showMatchPattern(c.MExp)), colon()), p.showExpr(c.Exp))
}

func (p *DefaultPrettyPrinter) showPatternMatchCaseAss(c *PatternMatchCaseAss) sb.Doc {
	return sp(cat(sp(txt("case"), p.showMatchPattern(c.MExp)), colon()), p.showAss(c.Ass))
}

func (p *DefaultPrettyPrinter) showMatchPattern(expr MatchPattern) sb.Doc {
	switch x := expr.(type) {
	case *MatchBindVar:
		return txt(x.Name)
	case *MatchAdt:
		return cat(sp(txt(x.Clause.Name), txt("{")), cat(ssep(mapSlice(x.Expr, p.showMatchPattern), txt(",")), txt("}")))
	case *MatchValue:
		return cat(cat(txt("`"), p.showExpr(x.Exp)), txt("`"))
	case *MatchWildcard:
		return txt("_")
	}
	panic("showMatchPattern: unhandled pattern")
}

// ---- assertions ----

func (p *DefaultPrettyPrinter) showAss(a Assertion) sb.Doc {
	return cat(p.updatePositionStore(a, emptyDoc()), p.assBody(a))
}

func (p *DefaultPrettyPrinter) assBody(a Assertion) sb.Doc {
	switch x := a.(type) {
	case *SepAnd:
		return sp(sp(p.showAss(x.Left), txt("&&")), p.showAss(x.Right))
	case *ExprAssertion:
		return p.showExpr(x.Exp)
	case *Let:
		return sp(sp(sp(sp(txt("let"), p.showVar(x.Left)), txt("==")), parens(p.showExpr(x.Right))), sp(txt("in"), p.showAss(x.In)))
	case *PatternMatchAss:
		head := sp(txt("match"), p.showExpr(x.Exp))
		cases := ssep(mapSlice(x.Cases, p.showPatternMatchCaseAss), line())
		def := emptyDoc()
		if x.Default.Defined {
			def = sp(cat(line(), txt("default:")), p.showAss(x.Default.Value))
		}
		return sp(head, block(cat(cases, def)))
	case *MagicWand:
		return sp(sp(p.showAss(x.Left), txt("--*")), p.showAss(x.Right))
	case *Implication:
		return sp(sp(p.showExpr(x.Left), txt("==>")), p.showAss(x.Right))
	case *Access:
		if full, ok := x.P.(*FullPerm); ok && full != nil {
			return cat(txt("acc"), parens(p.showAcc(x.E)))
		}
		return cat(txt("acc"), parens(sp(cat(p.showAcc(x.E), comma()), p.showExpr(x.P))))
	case *SepForall:
		return sp(sp(sp(sp(txt("forall"), showVarDeclList(p, x.Vars)), txt("::")), p.showTriggers(x.Triggers)), p.showAss(x.Body))
	case TerminationMeasure:
		return p.showTerminationMeasure(x)
	}
	panic("assBody: unhandled assertion")
}

func (p *DefaultPrettyPrinter) showAcc(acc Accessible) sb.Doc {
	return cat(p.updatePositionStore(acc, emptyDoc()), p.accBody(acc))
}

func (p *DefaultPrettyPrinter) accBody(acc Accessible) sb.Doc {
	switch x := acc.(type) {
	case *AccessibleAddress:
		return p.showExpr(x.Op)
	case *AccessiblePredicate:
		return p.showPredicateAcc(x.Op)
	case *AccessibleExprAccess:
		return p.showExpr(x.Op)
	case *AccessiblePredExpr:
		return cat(p.showExpr(x.Op.Base), parens(p.showExprList(x.Op.Args)))
	}
	panic("accBody: unhandled accessible")
}

func (p *DefaultPrettyPrinter) showPredicateAcc(access PredicateAccess) sb.Doc {
	switch x := access.(type) {
	case *FPredicateAccess:
		return cat(txt(x.Pred.Name), parens(p.showExprList(x.Args)))
	case *MPredicateAccess:
		return cat(cat(cat(p.showExpr(x.Recv), dot()), txt(x.Pred.Name)), parens(p.showExprList(x.Args)))
	case *MemoryPredicateAccess:
		return cat(txt("memory"), parens(p.showExpr(x.Arg)))
	}
	panic("showPredicateAcc: unhandled predicate access")
}

func (p *DefaultPrettyPrinter) showTriggerExpr(expr TriggerExpr) sb.Doc {
	switch x := expr.(type) {
	case *AccessiblePredicate:
		return p.showPredicateAcc(x.Op)
	case Expr:
		return p.showExpr(x)
	}
	panic("showTriggerExpr: unhandled trigger expression")
}

func (p *DefaultPrettyPrinter) showTrigger(trigger *Trigger) sb.Doc {
	return showList(trigger.Exprs, p.showTriggerExpr)
}

func (p *DefaultPrettyPrinter) showTriggers(triggers []*Trigger) sb.Doc {
	return sp(sp(txt("{"), showList(triggers, p.showTrigger)), txt("}"))
}

// ---- expressions ----

func (p *DefaultPrettyPrinter) showExpr(e Expr) sb.Doc {
	return cat(p.updatePositionStore(e, emptyDoc()), p.exprBody(e))
}

func (p *DefaultPrettyPrinter) exprBody(e Expr) sb.Doc {
	if l, op, r, ok := binaryExprParts(e); ok {
		return parens(sp(sp(p.showExpr(l), txt(op)), p.showExpr(r)))
	}
	switch x := e.(type) {
	case *Unfolding:
		return sp(sp(sp(txt("unfolding"), p.showAss(x.Acc)), txt("in")), p.showExpr(x.In))
	case *Asserting:
		return sp(sp(sp(txt("asserting"), p.showAss(x.Assertion)), txt("in")), p.showExpr(x.In))
	case *PureLet:
		return sp(sp(sp(sp(txt("let"), p.showVar(x.Left)), txt("==")), parens(p.showExpr(x.Right))), sp(txt("in"), p.showExpr(x.In)))
	case *Old:
		return cat(txt("old"), parens(p.showExpr(x.Operand)))
	case *LabeledOld:
		return cat(cat(txt("old"), brackets(p.showProxy(x.Label))), parens(p.showExpr(x.Operand)))
	case *Conditional:
		return cat(cat(cat(p.showExpr(x.Cond), txt("?")), p.showExpr(x.Thn)), cat(txt(":"), p.showExpr(x.Els)))
	case *PureForall:
		return sp(sp(sp(sp(txt("forall"), showVarDeclList(p, x.Vars)), txt("::")), p.showTriggers(x.Triggers)), p.showExpr(x.Body))
	case *Exists:
		return sp(sp(sp(sp(txt("exists"), showVarDeclList(p, x.Vars)), txt("::")), p.showTriggers(x.Triggers)), p.showExpr(x.Body))
	case *FullPerm:
		return txt("write")
	case *NoPerm:
		return txt("none")
	case *FractionalPerm:
		return cat(cat(p.showExpr(x.Left), txt("/")), p.showExpr(x.Right))
	case *WildcardPerm:
		return txt("_")
	case *CurrentPerm:
		return cat(txt("perm"), parens(p.showAcc(x.Acc)))
	case *PermMinus:
		return cat(txt("-"), p.showExpr(x.Exp))
	case *PureFunctionCall:
		revealDoc := emptyDoc()
		if x.Reveal {
			revealDoc = txt("reveal")
		}
		return cat(sp(revealDoc, txt(x.Func.Name)), parens(p.showExprList(x.Args)))
	case *PureMethodCall:
		revealDoc := emptyDoc()
		if x.Reveal {
			revealDoc = txt("reveal ")
		}
		return cat(cat(cat(cat(revealDoc, p.showExpr(x.Recv)), dot()), txt(x.Meth.Name)), parens(p.showExprList(x.Args)))
	case *PureClosureCall:
		return sp(cat(p.showExpr(x.Closure), parens(p.showExprList(x.Args))), sp(txt("as"), p.showClosureSpec(x.Spec)))
	case *DomainFunctionCall:
		return cat(txt(x.Func.Name), parens(p.showExprList(x.Args)))
	case *ClosureObject:
		return txt(x.Func.Name)
	case *FunctionObject:
		return txt(x.Func.Name)
	case *MethodObject:
		return cat(cat(p.showExpr(x.Recv), dot()), txt(x.Meth.Name))
	case *ClosureImplements:
		return sp(sp(p.showExpr(x.Closure), txt("implements")), p.showClosureSpec(x.Spec))
	case *IndexedExp:
		return cat(p.showExpr(x.Base), brackets(p.showExpr(x.Index)))
	case *ArrayUpdate:
		return cat(p.showExpr(x.Base), brackets(sp(sp(p.showExpr(x.Left), txt("=")), p.showExpr(x.Right))))
	case *Length:
		return cat(txt("len"), parens(p.showExpr(x.Exp)))
	case *Capacity:
		return cat(txt("cap"), parens(p.showExpr(x.Exp)))
	case *RangeSequence:
		return cat(txt("seq"), brackets(sp(sp(p.showExpr(x.Low), txt("..")), p.showExpr(x.High))))
	case *GhostCollectionUpdate:
		return cat(p.showExpr(x.Base), brackets(sp(sp(p.showExpr(x.Left), txt("=")), p.showExpr(x.Right))))
	case *SequenceDrop:
		return cat(p.showExpr(x.Left), brackets(cat(p.showExpr(x.Right), colon())))
	case *SequenceTake:
		return cat(p.showExpr(x.Left), brackets(cat(colon(), p.showExpr(x.Right))))
	case *SequenceConversion:
		return cat(txt("seq"), parens(p.showExpr(x.Expr)))
	case *SetConversion:
		return cat(txt("set"), parens(p.showExpr(x.Expr)))
	case *MultisetConversion:
		return cat(txt("mset"), parens(p.showExpr(x.Expr)))
	case *MapKeys:
		return cat(txt("domain"), parens(p.showExpr(x.Exp)))
	case *MapValues:
		return cat(txt("range"), parens(p.showExpr(x.Exp)))
	case *MapConversion:
		return cat(txt("dict"), parens(p.showExpr(x.Expr)))
	case *Conversion:
		return cat(p.showType(x.NewType), parens(p.showExpr(x.Expr)))
	case *Receive:
		return sp(txt("<-"), p.showExpr(x.Channel))
	case *OptionNone:
		return cat(txt("none"), brackets(p.showType(x.Elem)))
	case *OptionSome:
		return cat(txt("some"), parens(p.showExpr(x.Exp)))
	case *OptionGet:
		return cat(txt("get"), parens(p.showExpr(x.Exp)))
	case *AdtDiscriminator:
		return cat(cat(p.showExpr(x.Base), txt(".")), p.showProxy(x.Clause))
	case *AdtDestructor:
		return cat(cat(p.showExpr(x.Base), txt(".")), p.showField(x.Field))
	case *PatternMatchExp:
		head := sp(txt("match"), p.showExpr(x.Exp))
		cases := ssep(mapSlice(x.Cases, p.showPatternMatchCaseExp), line())
		def := emptyDoc()
		if x.Default.Defined {
			def = sp(cat(line(), txt("default:")), p.showExpr(x.Default.Value))
		}
		return sp(head, block(cat(cases, def)))
	case *Slice:
		maxD := optOf(x.Max.Defined, x.Max.Value, func(e Expr) sb.Doc { return cat(txt(":"), p.showExpr(e)) })
		return cat(p.showExpr(x.Base), brackets(cat(cat(cat(p.showExpr(x.Low), txt(":")), p.showExpr(x.High)), maxD)))
	case *TypeAssertion:
		return cat(cat(p.showExpr(x.Exp), txt(".")), parens(p.showType(x.Arg)))
	case *TypeOf:
		return cat(txt("typeOf"), parens(p.showExpr(x.Exp)))
	case *ToInterface:
		return cat(txt("toInterface"), parens(p.showExpr(x.Exp)))
	case *IsBehaviouralSubtype:
		return sp(sp(p.showExpr(x.Subtype), txt("<:")), p.showExpr(x.Supertype))
	case *IsComparableType:
		return cat(txt("isComparableType"), parens(p.showExpr(x.Exp)))
	case *IsComparableInterface:
		return cat(txt("isComparableInterface"), parens(p.showExpr(x.Exp)))
	case *PredicateConstructor:
		return cat(p.showProxy(x.Proxy), braces(showList(x.Args, func(o ExprOpt) sb.Doc {
			if o.Defined {
				return p.showExpr(o.Value)
			}
			return txt("_")
		})))
	case *BoolTExpr:
		return txt("bool")
	case *StringTExpr:
		return txt("string")
	case *IntTExpr:
		return txt(x.Kind.Name())
	case *Float32TExpr:
		return txt("float32")
	case *Float64TExpr:
		return txt("float64")
	case *PermTExpr:
		return txt("perm")
	case *PointerTExpr:
		return cat(txt("*"), p.showExpr(x.Elems))
	case *StructTExpr:
		return cat(txt("struct"), braces(showList(x.Fields, func(f struct {
			F0 string
			F1 Expr
			F2 bool
		}) sb.Doc {
			return sp(cat(txt(f.F0), colon()), p.showExpr(f.F1))
		})))
	case *ArrayTExpr:
		return cat(brackets(txt(x.Length.String())), p.showExpr(x.Elems))
	case *SliceTExpr:
		return cat(brackets(emptyDoc()), p.showExpr(x.Elems))
	case *MapTExpr:
		return cat(txt("map"), brackets(sp(cat(p.showExpr(x.Keys), comma()), p.showExpr(x.Elems))))
	case *SequenceTExpr:
		return cat(txt("seq"), brackets(p.showExpr(x.Elems)))
	case *SetTExpr:
		return cat(txt("set"), brackets(p.showExpr(x.Elems)))
	case *MultisetTExpr:
		return cat(txt("mset"), brackets(p.showExpr(x.Elems)))
	case *MathMapTExpr:
		return cat(txt("dict"), brackets(sp(cat(p.showExpr(x.Keys), comma()), p.showExpr(x.Elems))))
	case *OptionTExpr:
		return cat(txt("option"), brackets(p.showExpr(x.Elems)))
	case *TupleTExpr:
		return parens(p.showExprList(x.Elems))
	case *DefinedTExpr:
		return txt(x.Name)
	case *Low:
		return cat(txt("low"), parens(p.showExpr(x.Exp)))
	case *LowContext:
		return txt("low_context")
	case *Rel:
		return cat(txt("rel"), parens(sp(cat(p.showExpr(x.Exp), comma()), p.showExpr(x.Lit))))
	case *DfltVal:
		return cat(txt("dflt"), brackets(p.showType(x.Typ)))
	case *Tuple:
		return parens(p.showExprList(x.Args))
	case *Deref:
		return cat(txt("*"), p.showExpr(x.Exp))
	case *Ref:
		return cat(txt("&"), p.showAddressable(x.Ref))
	case *FieldRef:
		return cat(cat(p.showExpr(x.Recv), txt(".")), txt(x.Field.Name))
	case *StructUpdate:
		return cat(p.showExpr(x.Base), brackets(sp(sp(p.showField(x.Field), txt(":=")), p.showExpr(x.NewVal))))
	case *Negation:
		return cat(txt("!"), p.showExpr(x.Operand))
	case *BitNeg:
		return cat(txt("^"), p.showExpr(x.Op))
	case Lit:
		return p.showLit(x)
	case Var:
		return p.showVar(x)
	}
	panic("exprBody: unhandled expression")
}

func (p *DefaultPrettyPrinter) showAddressable(a Addressable) sb.Doc {
	return p.showExpr(AddressableOp(a))
}

// ---- literals ----

func (p *DefaultPrettyPrinter) showGhostCollectionLiteral(front string, typ Type, exprs []Expr) sb.Doc {
	return sp(cat(txt(front), brackets(p.showType(typ))),
		braces(cat(cat(space(), p.showExprList(exprs)), optOf(len(exprs) > 0, space(), func(d sb.Doc) sb.Doc { return d }))))
}

func (p *DefaultPrettyPrinter) showLit(l Lit) sb.Doc {
	switch x := l.(type) {
	case *IntLit:
		prefix := ""
		switch x.Base {
		case util.Binary:
			prefix = "0b"
		case util.Octal:
			prefix = "0o"
		case util.Decimal:
			prefix = ""
		case util.Hexadecimal:
			prefix = "0x"
		}
		return txt(prefix + x.V.Text(x.Base.Base()))
	case *StringLit:
		return txt(x.S.Quoted())
	case *PermLit:
		return cat(txt("perm"), parens(cat(cat(txt(x.Dividend.String()), txt("/")), txt(x.Divisor.String()))))
	case *BoolLit:
		if x.B {
			return txt("true")
		}
		return txt("false")
	case *NilLit:
		return parens(cat(txt("nil"), cat(txt(":"), p.showType(x.Typ))))
	case *FunctionLit:
		header := sp(cat(cat(sp(txt("func"), p.showProxy(x.Name)), p.showCaptured(x.Captured)), parens(p.showFormalArgList(x.Args))), parens(showVarDeclList(p, x.Results)))
		return cat(cat(header, spec(p.showSpec(x.Pres, x.Posts, x.TerminationMeasures, x.BackendAnnotations))),
			optOf[Stmt](x.Body != nil, x.Body, func(b Stmt) sb.Doc { return block(p.showStmt(b)) }))
	case *PureFunctionLit:
		header := sp(cat(cat(sp(txt("pure func"), p.showProxy(x.Name)), p.showCaptured(x.Captured)), parens(p.showFormalArgList(x.Args))), parens(showVarDeclList(p, x.Results)))
		return cat(cat(header, spec(p.showSpec(x.Pres, x.Posts, x.TerminationMeasures, x.BackendAnnotations))),
			optOf(x.Body.Defined, x.Body.Value, func(b Expr) sb.Doc { return block(sp(txt("return"), p.showExpr(b))) }))
	case *ArrayLit:
		lenP := brackets(txt(x.Length.String()))
		typP := p.showType(x.MemberType)
		exprsP := braces(cat(space(), cat(p.showIndexedExprMap(x.Elems), optOf(x.Elems.Len() > 0, space(), func(d sb.Doc) sb.Doc { return d }))))
		return sp(cat(lenP, typP), exprsP)
	case *SequenceLit:
		exprsP := braces(cat(space(), cat(p.showIndexedExprMap(x.Elems), optOf(x.Elems.Len() > 0, space(), func(d sb.Doc) sb.Doc { return d }))))
		return sp(cat(txt("seq"), brackets(p.showType(x.MemberType))), exprsP)
	case *StructLit:
		return cat(p.showType(x.Typ), braces(p.showExprList(x.Args)))
	case *SetLit:
		return p.showGhostCollectionLiteral("set", x.MemberType, x.Exprs)
	case *MultisetLit:
		return p.showGhostCollectionLiteral("mset", x.MemberType, x.Exprs)
	case *MathMapLit:
		entriesDoc := showList(x.Entries, func(e struct{ F0, F1 Expr }) sb.Doc {
			return sp(cat(p.showExpr(e.F0), colon()), p.showExpr(e.F1))
		})
		return sp(p.showType(x.GetTyp()), braces(cat(cat(space(), entriesDoc), optOf(len(x.Entries) > 0, space(), func(d sb.Doc) sb.Doc { return d }))))
	case *AdtConstructorLit:
		return cat(txt(x.Clause.Name), braces(p.showExprList(x.Args)))
	}
	panic("showLit: unhandled literal")
}

// ---- variables ----

func (p *DefaultPrettyPrinter) showVar(v Var) sb.Doc {
	switch x := v.(type) {
	case *BoundVar:
		return txt(x.Id)
	case *ParameterIn:
		return txt(x.Id)
	case *ParameterOut:
		return txt(x.Id)
	case *LocalVar:
		return txt(x.Id)
	case *GlobalConstVal:
		return txt(x.Id)
	case *GlobalVar:
		return txt(x.Name.Name)
	}
	panic("showVar: unhandled var")
}

func (p *DefaultPrettyPrinter) showVarDecl(v Var) sb.Doc {
	switch x := v.(type) {
	case *BoundVar:
		return sp(cat(txt(x.Id), colon()), p.showType(x.Typ))
	case *ParameterIn:
		return sp(cat(txt(x.Id), colon()), p.showType(x.Typ))
	case *ParameterOut:
		return sp(cat(txt(x.Id), colon()), p.showType(x.Typ))
	case *LocalVar:
		return sp(cat(txt(x.Id), colon()), p.showType(x.Typ))
	case *GlobalConstVal:
		return sp(cat(txt(x.Id), colon()), p.showType(x.Typ))
	case *GlobalVar:
		return sp(cat(txt(x.Name.Name), colon()), p.showType(x.Typ))
	}
	panic("showVarDecl: unhandled var")
}

// ---- types, lists, maps ----

// showType is the Go port of Scala showType; PrettyType prints its cached toString.
func (p *DefaultPrettyPrinter) showType(typ Type) sb.Doc {
	return txt(typ.String())
}

// showList is the Go port of showList: elements joined by ", ".
func showList[T any](list []T, f func(T) sb.Doc) sb.Doc {
	return ssep(mapSlice(list, f), cat(comma(), space()))
}

// mapSlice applies f to each element (Scala list map f).
func mapSlice[T, R any](list []T, f func(T) R) []R {
	out := make([]R, len(list))
	for i, x := range list {
		out[i] = f(x)
	}
	return out
}

func sortedIntKeys[V any](m map[int]V) []int {
	keys := make([]int, 0, len(m))
	for k := range m {
		keys = append(keys, k)
	}
	sort.Ints(keys)
	return keys
}

// optionalExprs returns the single element of an Option as a slice (Scala capArg.toVector).
func optionalExprs(o ExprOpt) []Expr {
	if !o.Defined {
		return nil
	}
	return []Expr{o.Value}
}

// ---- ShortPrettyPrinter overrides (Scala override defs) ----

func (s *ShortPrettyPrinter) shortShowFunction(f *Function) sb.Doc {
	header := sp(cat(sp(txt("func"), txt(f.Name.Name)), parens(s.showFormalArgList(f.Args))), parens(showVarDeclList(s.DefaultPrettyPrinter, f.Results)))
	return cat(header, spec(s.showSpec(f.Pres, f.Posts, f.TerminationMeasures, f.BackendAnnotations)))
}

func (s *ShortPrettyPrinter) shortShowPureFunction(f *PureFunction) sb.Doc {
	prefix := txt("pure func")
	if f.IsOpaque {
		prefix = txt("pure opaque func")
	}
	header := sp(cat(sp(prefix, txt(f.Name.Name)), parens(s.showFormalArgList(f.Args))), parens(showVarDeclList(s.DefaultPrettyPrinter, f.Results)))
	return cat(header, spec(s.showSpec(f.Pres, f.Posts, f.TerminationMeasures, f.BackendAnnotations)))
}

func (s *ShortPrettyPrinter) shortShowMethod(m *Method) sb.Doc {
	header := sp(cat(sp(sp(txt("func"), parens(s.showVarDecl(m.Receiver))), txt(m.Name.Name)), parens(s.showFormalArgList(m.Args))), parens(showVarDeclList(s.DefaultPrettyPrinter, m.Results)))
	return cat(header, spec(s.showSpec(m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations)))
}

func (s *ShortPrettyPrinter) shortShowPureMethod(m *PureMethod) sb.Doc {
	prefix := txt("pure func")
	if m.IsOpaque {
		prefix = txt("pure opaque func")
	}
	header := sp(cat(sp(sp(prefix, parens(s.showVarDecl(m.Receiver))), txt(m.Name.Name)), parens(s.showFormalArgList(m.Args))), parens(showVarDeclList(s.DefaultPrettyPrinter, m.Results)))
	return cat(header, spec(s.showSpec(m.Pres, m.Posts, m.TerminationMeasures, m.BackendAnnotations)))
}

func (s *ShortPrettyPrinter) shortShowFPredicate(p *FPredicate) sb.Doc {
	return sp(txt("pred"), cat(txt(p.Name.Name), parens(s.showFormalArgList(p.Args))))
}

func (s *ShortPrettyPrinter) shortShowMPredicate(p *MPredicate) sb.Doc {
	return sp(sp(txt("pred"), parens(s.showVarDecl(p.Receiver))), cat(txt(p.Name.Name), parens(s.showFormalArgList(p.Args))))
}

// shortShowStmt is the Scala ShortPrettyPrinter.showStmt override. Cases not listed there
// (FunctionCall, MethodCall, ClosureCall) defer to the default printer, as `super.showStmt(s)` does.
func (s *ShortPrettyPrinter) shortShowStmt(st Stmt) sb.Doc {
	switch x := st.(type) {
	case *MethodBody:
		return sp(txt("decl"), s.showBlockDeclList(x.Decls))
	case *MethodBodySeqn:
		return emptyDoc()
	case *Block:
		return sp(txt("decl"), s.showBlockDeclList(x.Decls))
	case *Seqn:
		return emptyDoc()
	case *Label:
		return s.showProxy(x.Id)
	case *If:
		return sp(sp(sp(cat(txt("if"), parens(s.showExpr(x.Cond))), txt("{...}")), txt("else")), txt("{...}"))
	case *While:
		return cat(cat(cat(cat(txt("while"), parens(s.showExpr(x.Cond))), line()),
			hcat(mapSlice(x.Invs, func(a Assertion) sb.Doc { return cat(cat(txt("invariant "), s.showAss(a)), line()) }))),
			optOf(x.TerminationMeasure.Defined, x.TerminationMeasure.Value, func(m TerminationMeasure) sb.Doc {
				return cat(cat(txt("decreases"), s.showTerminationMeasure(m)), line())
			}))
	case *SafeMapLookup:
		return sp(sp(sp(cat(s.showVar(x.ResTarget), comma()), s.showVar(x.SuccessTarget)), txt("=")), s.showExpr(x.MapLookup))
	case *FunctionCall, *MethodCall, *ClosureCall:
		return s.DefaultPrettyPrinter.defaultShowStmt(st)
	case *SpecImplementationProof:
		return sp(sp(sp(txt("proof"), s.showExpr(x.Closure)), txt("implements")), s.show(x.Spec))
	case *AssertByProof:
		return sp(sp(sp(txt("assert"), s.showAss(x.Ass)), txt("by")), txt("{...}"))
	case *AssertByContra:
		return sp(sp(sp(sp(txt("assert"), s.showAss(x.Ass)), txt("by")), txt("contra")), txt("{...}"))
	case *PackageWand:
		return sp(txt("package"), s.showAss(x.Wand))
	case *PatternMatchStmt:
		prefix := emptyDoc()
		if x.Strict {
			prefix = txt("!")
		}
		return sp(sp(cat(prefix, txt("match")), s.showExpr(x.Exp)), block(ssep(mapSlice(x.Cases, s.showPatternMatchCaseStmt), line())))
	case *Outline:
		return cat(spec(cat(s.showPreconditions(x.Pres), cat(s.showPostconditions(x.Posts), s.showTerminationMeasures(x.TerminationMeasures)))),
			cat(s.showBackendAnnotations(x.BackendAnnotations), txt("outline")))
	case *Critical:
		return sp(txt("critical"), s.showExpr(x.Inv))
	}
	return s.DefaultPrettyPrinter.stmtBody(st)
}
