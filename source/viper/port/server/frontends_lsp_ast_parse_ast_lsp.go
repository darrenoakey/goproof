// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/ParseAstLsp.scala

package server

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type HasCodeLensObjT struct{ _ byte }

var HasCodeLensObj = &HasCodeLensObjT{}

func (*HasCodeLensObjT) Apply(p *silver.PProgram) []*CodeLens {
	return rt.Flatten(silver.PNode_DeepCollect(p, rt.EmptyPF[silver.PNode, []*CodeLens]()))
}

type HasDocumentSymbolObjT struct{ _ byte }

var HasDocumentSymbolObj = &HasDocumentSymbolObjT{}

func (o *HasDocumentSymbolObjT) Apply(p silver.PNode) []*DocumentSymbol {
	// getSymbol andThen { case Some(s) => s }
	get := func(n silver.PNode) (*DocumentSymbol, bool) { return o.GetSymbol(n).Unpack() }
	return rt.FlatMap(p.Subnodes(), func(n silver.PNode) []*DocumentSymbol {
		return silver.PNode_ShallowCollect(n, get)
	})
}

func (*HasDocumentSymbolObjT) GetSymbol(p silver.PNode) rt.Option[*DocumentSymbol] {
	switch p := p.(type) {
	case silver.PDeclaration:
		return PLspDeclaration.GetSymbol(p)
	case *silver.PImport:
		return PLspImport.GetSymbol(p)
	default:
		return rt.None[*DocumentSymbol]()
	}
}

type HasHoverHintsObjT struct{ _ byte }

var HasHoverHintsObj = &HasHoverHintsObjT{}

func (*HasHoverHintsObjT) Apply(p *silver.PProgram) []*HoverHint {
	hints := rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*HoverHint, bool) {
		switch n := n.(type) {
		case silver.PIdnUse:
			return PLspIdnUse.GetHoverHints(n), true
		case silver.PExp:
			return PLspExp.GetHoverHints(n), true
		case silver.PDeclaration:
			return PLspDeclaration.GetHoverHints(n), true
		case *silver.PReserved:
			return PLspReserved.GetHoverHints(n), true
		}
		return nil, false
	}))
	return rt.DistinctBy(hints, func(h *HoverHint) rt.Tuple2[rt.Option[rt.Tuple2[int, int]], string] {
		return rt.T2(rt.HeadOption(h.Bound().RangePositions()).Map(func(rp *RangePosition) rt.Tuple2[int, int] {
			return rt.T2(rp.Start().Line(), rp.Start().Column())
		}), h.Hint())
	})
}

type HasGotoDefinitionsObjT struct{ _ byte }

var HasGotoDefinitionsObj = &HasGotoDefinitionsObjT{}

func (*HasGotoDefinitionsObjT) Apply(p *silver.PProgram) []*GotoDefinition {
	return rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*GotoDefinition, bool) {
		switch n := n.(type) {
		case silver.PIdnUse:
			return PLspIdnUse.GetGotoDefinitions(n), true
		case silver.PDeclaration:
			return PLspDeclaration.GetGotoDefinitions(n), true
		}
		return nil, false
	}))
}

type HasReferenceTosObjT struct{ _ byte }

var HasReferenceTosObj = &HasReferenceTosObjT{}

func (*HasReferenceTosObjT) Apply(p *silver.PProgram) []*ReferenceTo {
	return rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*ReferenceTo, bool) {
		switch n := n.(type) {
		case silver.PIdnUse:
			return PLspIdnUse.GetReferenceTos(n), true
		case silver.PDeclaration:
			return PLspDeclaration.GetReferenceTos(n), true
		}
		return nil, false
	}))
}

// parseAstLspGrouped is the runtime test `case d: PGrouped[_, _]`.
type parseAstLspGrouped interface {
	silver.PNode
	Is_PGrouped()
	L() *silver.PReserved
	R() *silver.PReserved
}

type HasFoldingRangesObjT struct{ _ byte }

var HasFoldingRangesObj = &HasFoldingRangesObjT{}

func (*HasFoldingRangesObjT) Apply(p *silver.PProgram) []*FoldingRange {
	foldingRange := func(rp *RangePosition) *FoldingRange { return NewFoldingRange(rp, false, false, "region") }
	return rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*FoldingRange, bool) {
		if c, ok := n.(silver.PCallable); ok {
			thisRange := RangePositionObj.Apply2(c).Filter(func(rp *RangePosition) bool { return rp.Start().Line() != rp.End_().Line() })
			bodyRange := c.Body().FlatMap(func(b silver.PNode) rt.Option[*RangePosition] { return RangePositionObj.Apply2(b) })
			sameStart := thisRange.IsDefined() && bodyRange.IsDefined() &&
				thisRange.Get().Start().Line() == bodyRange.Get().Start().Line()
			if sameStart {
				return nil, true
			}
			return thisRange.Map(foldingRange).ToSeq(), true
		}
		if d, ok := n.(parseAstLspGrouped); ok {
			_, isL := d.L().Rs().(*silver.LBraceT)
			_, isR := d.R().Rs().(*silver.RBraceT)
			if isL && isR {
				return RangePositionObj.Apply2(d).Map(foldingRange).ToSeq(), true
			}
		}
		return nil, false
	}))
}

type HasInlayHintsObjT struct{ _ byte }

var HasInlayHintsObj = &HasInlayHintsObjT{}

func (*HasInlayHintsObjT) Apply(p *silver.PProgram, beginnerMode bool) []*InlayHint {
	hints := rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*InlayHint, bool) {
		if n, ok := n.(*silver.PCall); ok && !beginnerMode {
			return PLspCall.GetInlayHints(n), true
		}
		if n, ok := n.(*silver.PLet); ok {
			return PLspLet.GetInlayHints(n), true
		}
		return nil, false
	}))
	return rt.DistinctBy(hints, func(h *InlayHint) rt.Tuple2[*RangePosition, []string] {
		return rt.T2(h.Position(), rt.Map1(h.Label(), func(l *InlayHintLabelPart) string { return l.Value() }))
	})
}

type HasSemanticHighlightsObjT struct{ _ byte }

var HasSemanticHighlightsObj = &HasSemanticHighlightsObjT{}

func (*HasSemanticHighlightsObjT) Apply(p *silver.PProgram) []*SemanticHighlight {
	return rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*SemanticHighlight, bool) {
		switch n := n.(type) {
		case *silver.PAnnotation:
			return PLspAnnotation.GetSemanticHighlights(n), true
		case *silver.PStringLiteral:
			return PLspStringLiteral.GetSemanticHighlights(n), true
		case silver.PIdnUse:
			return PLspIdnUse.GetSemanticHighlights(n), true
		case *silver.PReserved:
			return PLspReserved.GetSemanticHighlights(n), true
		case silver.PDeclaration:
			return PLspDeclaration.GetSemanticHighlights(n), true
		}
		return nil, false
	}))
}

type HasSignatureHelpsObjT struct{ _ byte }

var HasSignatureHelpsObj = &HasSignatureHelpsObjT{}

func (*HasSignatureHelpsObjT) Apply(p *silver.PProgram) []*SignatureHelp_SignatureHelp {
	return rt.Flatten(silver.PNode_DeepCollect(p, func(node silver.PNode) ([]*SignatureHelp_SignatureHelp, bool) {
		n, ok := node.(silver.PCallable)
		if !ok {
			return nil, false
		}
		noF := rt.EmptyPF[silver.PNode, string]()
		bound := NewSelectionBoundKeyword(n.Idndef().Name())
		nArgs := n.Args()
		// Start
		start := NewSignatureHelpPart(false, fmt.Sprintf("%s %s%s", n.Keyword().Pretty(noF), n.Idndef().Pretty(noF), nArgs.L().Pretty(noF)), rt.None[string]())
		// Args
		faToSigHelpPart := func(fa silver.PAnyFormalArgDecl) *SignatureHelpPart {
			return NewSignatureHelpPart(true, fa.Pretty(noF), rt.None[string]())
		}
		args := rt.Concat(
			nArgs.Inner().First().Map(faToSigHelpPart).ToSeq(),
			rt.FlatMap(nArgs.Inner().Inner(), func(t rt.Tuple2[*silver.PReserved, silver.PAnyFormalArgDecl]) []*SignatureHelpPart {
				c, fa := t.F1, t.F2
				return []*SignatureHelpPart{NewSignatureHelpPart(false, c.Pretty(noF), rt.None[string]()), faToSigHelpPart(fa)}
			}))
		// Tail
		returnNodes := rt.MkString(rt.Map1(n.ReturnNodes(), func(r silver.PNode) string { return r.Pretty(noF) }), "", "", "")
		tail := NewSignatureHelpPart(false, nArgs.R().Pretty(noF)+returnNodes, rt.None[string]())
		return []*SignatureHelp_SignatureHelp{
			NewSignatureHelp_SignatureHelp(rt.Append(rt.Prepend(start, args), tail), PLspDeclaration.Documentation(n), bound),
		}, true
	}))
}

type HasSuggestionScopeRangesObjT struct{ _ byte }

var HasSuggestionScopeRangesObj = &HasSuggestionScopeRangesObjT{}

func (*HasSuggestionScopeRangesObjT) Apply(p *silver.PProgram) []*SuggestionScopeRange {
	in := func(rp rt.Option[*RangePosition], scope SuggestionScope) rt.Option[*SuggestionScopeRange] {
		return rp.Map(func(rp *RangePosition) *SuggestionScopeRange { return NewSuggestionScopeRange(rp, scope) })
	}
	body := func(b rt.Option[silver.PNode]) rt.Option[*RangePosition] {
		return b.FlatMap(func(b silver.PNode) rt.Option[*RangePosition] { return RangePositionObj.Apply2(b) })
	}
	return rt.Concat(
		rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*SuggestionScopeRange, bool) {
			switch n := n.(type) {
			case silver.PAnyFunction:
				return rt.Concat(
					in(RangePositionObj.Apply2(n), CallableSignatureScope).ToSeq(),
					in(body(n.Body()), ExpressionScope).ToSeq()), true
			case *silver.PDomain:
				return in(RangePositionObj.Apply2(n.Members()), DomainScope).ToSeq(), true
			case *silver.PMethod:
				return rt.Concat(
					in(RangePositionObj.Apply2(n), CallableSignatureScope).ToSeq(),
					in(body(n.Body()), StatementScope).ToSeq()), true
			}
			return nil, false
		})),
		rt.FlattenOptions(silver.PNode_ShallowCollect(p, func(n silver.PNode) (rt.Option[*SuggestionScopeRange], bool) {
			if n, ok := n.(silver.PExp); ok {
				return in(RangePositionObj.Apply2(n), ExpressionScope), true
			}
			return rt.None[*SuggestionScopeRange](), false
		})))
}

type HasCompletionProposalsObjT struct{ _ byte }

var HasCompletionProposalsObj = &HasCompletionProposalsObjT{}

func (*HasCompletionProposalsObjT) Apply(p *silver.PProgram) []*CompletionProposal {
	return rt.Concat(
		DefaultCompletionProposals.GetCompletionProposals(),
		rt.Flatten(silver.PNode_DeepCollect(p, func(n silver.PNode) ([]*CompletionProposal, bool) {
			if n, ok := n.(silver.PDeclaration); ok {
				return PLspDeclaration.GetCompletionProposals(n), true
			}
			return nil, false
		})))
}

////
// Identifiers (uses and definitions)
////

type PLspIdnUseT struct{ _ byte }

var PLspIdnUse = &PLspIdnUseT{}

func (*PLspIdnUseT) GetSemanticHighlights(self silver.PIdnUse) []*SemanticHighlight {
	d, okD := self.Decl().Unpack()
	sp, okSp := RangePositionObj.Apply2(self).Unpack()
	if okD && okSp {
		var modification []*rt.EnumValue
		if self.AssignUse() {
			modification = []*rt.EnumValue{TokenModifier.Modification()}
		}
		return []*SemanticHighlight{
			NewSemanticHighlight(sp, PLspDeclaration.TokenType(d), rt.Concat(modification, PLspDeclaration.TokenModifiers(d))),
		}
	}
	return nil
}

func (*PLspIdnUseT) Decls(self silver.PIdnUse) []rt.Tuple2[*RangePosition, silver.PDeclarationInner] {
	return rt.FlatMap(RangePositionObj.Apply2(self).ToSeq(), func(ip *RangePosition) []rt.Tuple2[*RangePosition, silver.PDeclarationInner] {
		var decls []silver.PDeclarationInner
		if i, ok := self.(silver.PIdnUseName); ok {
			decls = i.Decls()
		} else {
			decls = self.Decl().ToSeq()
		}
		return rt.Map1(decls, func(d silver.PDeclarationInner) rt.Tuple2[*RangePosition, silver.PDeclarationInner] { return rt.T2(ip, d) })
	})
}

func (o *PLspIdnUseT) GetHoverHints(self silver.PIdnUse) []*HoverHint {
	return rt.Map1(o.Decls(self), func(t rt.Tuple2[*RangePosition, silver.PDeclarationInner]) *HoverHint {
		ip, d := t.F1, t.F2
		return NewHoverHint(PLspDeclaration.Hint(d), PLspDeclaration.Documentation(d), rt.Some(ip), NewSelectionBoundScope(ip))
	})
}

func (o *PLspIdnUseT) GetGotoDefinitions(self silver.PIdnUse) []*GotoDefinition {
	return rt.FlatMap(o.Decls(self), func(d rt.Tuple2[*RangePosition, silver.PDeclarationInner]) []*GotoDefinition {
		ip, okIp := PLspDeclaration.IdndefRange(d.F2).Unpack()
		dp, okDp := PLspDeclaration.DeclRange(d.F2).Unpack()
		if okIp && okDp {
			return []*GotoDefinition{NewGotoDefinition(dp, ip, NewSelectionBoundScope(d.F1))}
		}
		return nil
	})
}

func (o *PLspIdnUseT) GetReferenceTos(self silver.PIdnUse) []*ReferenceTo {
	return rt.FlatMap(o.Decls(self), func(d rt.Tuple2[*RangePosition, silver.PDeclarationInner]) []*ReferenceTo {
		return PLspDeclaration.IdndefRange(d.F2).Map(func(ip *RangePosition) *ReferenceTo { return NewReferenceTo(ip, d.F1) }).ToSeq()
	})
}

////
// Keywords
////

type PLspReservedT struct{ _ byte }

var PLspReserved = &PLspReservedT{}

func (*PLspReservedT) GetSemanticHighlights(self *silver.PReserved) []*SemanticHighlight {
	sp, okSp := RangePositionObj.Apply2(self).Unpack()
	tokenType, okType := PLspReservedString.MaybeTokenType(self.Rs()).Unpack()
	if okSp && okType {
		return []*SemanticHighlight{NewSemanticHighlight(sp, tokenType, PLspReservedString.TokenModifiers(self.Rs()))}
	}
	return nil
}

func (*PLspReservedT) GetHoverHints(self *silver.PReserved) []*HoverHint {
	skip := Documentation.Skip(self.Rs())
	rp, okRp := RangePositionObj.Apply2(self).Unpack()
	if !skip && okRp {
		return []*HoverHint{NewHoverHint(self.Pretty(rt.EmptyPF[silver.PNode, string]()), Documentation.Apply(self.Rs()), rt.Some(rp), NewSelectionBoundScope(rp))}
	}
	return nil
}

type PLspReservedStringT struct{ _ byte }

var PLspReservedString = &PLspReservedStringT{}

func (*PLspReservedStringT) MaybeTokenType(self silver.PReservedString) rt.Option[*rt.EnumValue] {
	switch self.(type) {
	case silver.PKeywordLang:
		return rt.Some(TokenType.Keyword())
	case silver.PKeywordStmt:
		return rt.Some(TokenType.Keyword())
	case silver.PKeywordType:
		return rt.Some(TokenType.Type())
	case silver.PKeywordConstant:
		return rt.Some(TokenType.Keyword())
	case silver.PSymbolLang:
		return rt.None[*rt.EnumValue]()
	case silver.POperatorKeyword:
		return rt.Some(TokenType.Keyword())
	case silver.POperator:
		return rt.Some(TokenType.Operator())
	default:
		return rt.None[*rt.EnumValue]()
	}
}

func (*PLspReservedStringT) TokenModifiers(self silver.PReservedString) []*rt.EnumValue {
	if _, ok := self.(silver.PKeywordStmt); ok {
		return []*rt.EnumValue{TokenModifier.ControlFlow()}
	}
	return nil
}

////
// Operator applications
////

type PLspExpT struct{ _ byte }

var PLspExp = &PLspExpT{}

func (*PLspExpT) Ops(self silver.PExp) []*silver.PReserved {
	return rt.FlatMap(self.Subnodes(), func(n silver.PNode) []*silver.PReserved {
		return rt.FlattenOptions(silver.PNode_ShallowCollect(n, func(n silver.PNode) (rt.Option[*silver.PReserved], bool) {
			if r, ok := n.(*silver.PReserved); ok {
				if _, isOp := r.Rs().(silver.POperator); isOp {
					return rt.Some(r), true
				}
			}
			if _, ok := n.(silver.PExp); ok {
				return rt.None[*silver.PReserved](), true
			}
			return rt.None[*silver.PReserved](), false
		}))
	})
}

func (o *PLspExpT) Hovers(self silver.PExp) []*RangePosition {
	return rt.FlatMap(o.Ops(self), func(op *silver.PReserved) []*RangePosition { return RangePositionObj.Apply2(op).ToSeq() })
}

func (*PLspExpT) Hint(self silver.PExp) string {
	pretty := self.Pretty(func(n silver.PNode) (string, bool) {
		if e, ok := n.(silver.PExp); ok && !rt.Equal(e, self) {
			return e.Typ().Pretty(rt.EmptyPF[silver.PNode, string]()), true
		}
		return "", false
	})
	return fmt.Sprintf("%s: %s", pretty, self.Typ().Pretty(rt.EmptyPF[silver.PNode, string]()))
}

func (o *PLspExpT) Documentation(self silver.PExp) rt.Option[string] {
	docs := rt.FlatMap(o.Ops(self), func(op *silver.PReserved) []rt.Tuple2[*silver.PReserved, string] {
		return Documentation.Apply(op.Rs()).Map(func(doc string) rt.Tuple2[*silver.PReserved, string] { return rt.T2(op, doc) }).ToSeq()
	})
	switch len(docs) {
	case 0:
		return rt.None[string]()
	case 1:
		return rt.Some(docs[0].F2)
	default:
		return rt.Some(rt.MkString(rt.Map1(docs, func(doc rt.Tuple2[*silver.PReserved, string]) string {
			return fmt.Sprintf("`%s`: %s", doc.F1.Display(), doc.F2)
		}), "", "\n\n---\n\n", ""))
	}
}

func (o *PLspExpT) GetHoverHints(self silver.PExp) []*HoverHint {
	return rt.Map1(o.Hovers(self), func(hp *RangePosition) *HoverHint {
		return NewHoverHint(o.Hint(self), o.Documentation(self), RangePositionObj.Apply2(self), NewSelectionBoundScope(hp))
	})
}

type PLspCallT struct{ _ byte }

var PLspCall = &PLspCallT{}

func (*PLspCallT) FormalArgs(self *silver.PCall) rt.Option[[]silver.PAnyFormalArgDecl] {
	return self.CallableIdnref().Decl().Map(func(d silver.PDeclarationInner) []silver.PAnyFormalArgDecl {
		return d.(silver.PCallable).FormalArgs()
	})
}

func (*PLspCallT) IdnUseMatchesArg(decl *silver.PIdnDef, use *silver.PIdnRef) bool {
	d := strings.ToLower(decl.Name())
	parts := rt.JavaSplit(strings.ToLower(use.Name()), "_")
	return rt.Head(parts) == d || rt.Last(parts) == d
}

func (o *PLspCallT) InlayHint(idndef *silver.PIdnDef, arg silver.PExp) rt.Option[*InlayHint] {
	if use, ok := arg.(*silver.PIdnUseExp); ok && o.IdnUseMatchesArg(idndef, use.Idnref()) {
		return rt.None[*InlayHint]()
	}
	return RangePositionObj.Apply2(arg).Map(func(argRp *RangePosition) *InlayHint {
		declName := NewInlayHintLabelPart(idndef.Pretty(rt.EmptyPF[silver.PNode, string]()), rt.None[string](), RangePositionObj.Apply2(idndef))
		label := []*InlayHintLabelPart{declName, NewInlayHintLabelPart(":", rt.None[string](), rt.None[*RangePosition]())}
		return NewInlayHint(argRp, label, rt.Some(InlayHintKind.Parameter()), false, true)
	})
}

func (o *PLspCallT) GetInlayHints(self *silver.PCall) []*InlayHint {
	return rt.FlatMap(o.FormalArgs(self).ToSeq(), func(formalArgs []silver.PAnyFormalArgDecl) []*InlayHint {
		return rt.FlatMap(rt.Zip(formalArgs, self.Args()), func(t rt.Tuple2[silver.PAnyFormalArgDecl, silver.PExp]) []*InlayHint {
			arg := t.F2
			if dfa, ok := t.F1.(*silver.PDomainFunctionArg); ok {
				if decl, ok := dfa.Name().Unpack(); ok {
					return o.InlayHint(decl, arg).ToSeq()
				}
			}
			if decl, ok := t.F1.(silver.PDeclaration); ok {
				return o.InlayHint(decl.Idndef(), arg).ToSeq()
			}
			return nil
		})
	})
}

////
// Statements
////

type PLspLetT struct{ _ byte }

var PLspLet = &PLspLetT{}

func (*PLspLetT) GetInlayHints(self *silver.PLet) []*InlayHint {
	if !self.Exp().Inner().Typ().IsValidOrUndeclared() {
		return nil
	}
	return RangePositionObj.Apply2(self.Variable()).Map(func(vp *RangePosition) *InlayHint {
		vp.SetStart(vp.End_())
		label := NewInlayHintLabelPart(fmt.Sprintf(": %s", self.Exp().Inner().Typ().Pretty(rt.EmptyPF[silver.PNode, string]())), rt.None[string](), rt.None[*RangePosition]())
		return NewInlayHint(vp, []*InlayHintLabelPart{label}, rt.Some(InlayHintKind.Type()), true, false)
	}).ToSeq()
}

////
// Members
////

type PLspImportT struct{ _ byte }

var PLspImport = &PLspImportT{}

func (*PLspImportT) GetSymbol(self *silver.PImport) rt.Option[*DocumentSymbol] {
	tp, okTp := RangePositionObj.Apply2(self).Unpack()
	fp, okFp := RangePositionObj.Apply2(self.File()).Unpack()
	resolved, okResolved := self.Resolved().Unpack()
	if okTp && okFp && okResolved {
		// We avoid any circular dependencies since `resolved` is only set for imports which caused a
		// file to actually be imported.
		return rt.Some(NewDocumentSymbol(resolved.GetFileName().String(), rt.None[string](), tp, fp, SymbolKind.File(), nil, rt.Some(resolved), nil))
	}
	return rt.None[*DocumentSymbol]()
}

type PLspDeclarationT struct{ _ byte }

var PLspDeclaration = &PLspDeclarationT{}

func (*PLspDeclarationT) TokenType(self silver.PDeclarationInner) *rt.EnumValue {
	switch self.(type) {
	case *silver.PFormalArgDecl:
		return TokenType.Parameter()
	case *silver.PFormalReturnDecl:
		return TokenType.Variable()
	case *silver.PLogicalVarDecl:
		return TokenType.Parameter()
	case *silver.PLetNestedScope:
		return TokenType.Parameter()
	case *silver.PLocalVarDecl:
		return TokenType.Variable()
	case *silver.PFieldDecl:
		return TokenType.Property()
	case *silver.PDefineParam:
		return TokenType.Parameter()
	case *silver.PTypeVarDecl:
		return TokenType.TypeParameter()
	case *silver.PLabel:
		return TokenType.Event()
	case *silver.PPredicate:
		return TokenType.Struct()
	case *silver.PDefine:
		return TokenType.Macro()
	case *silver.PDomain:
		return TokenType.Interface()
	case *silver.PMethod:
		return TokenType.Method()
	case *silver.PAdt:
		return TokenType.Enum()
	case *silver.PAdtConstructor:
		return TokenType.EnumMember()
	case *silver.PAdtFieldDecl:
		return TokenType.Function()

	case silver.PAnyFunction:
		return TokenType.Function()

	default:
		return TokenType.Comment()
	}
}

func (*PLspDeclarationT) TokenModifiers(self silver.PDeclarationInner) []*rt.EnumValue {
	switch self.(type) {
	case *silver.PFormalArgDecl:
		return []*rt.EnumValue{TokenModifier.Readonly()}
	case *silver.PLogicalVarDecl:
		return []*rt.EnumValue{TokenModifier.Readonly()}
	default:
		return nil
	}
}

func (o *PLspDeclarationT) GetSemanticHighlights(self silver.PDeclaration) []*SemanticHighlight {
	if sp, ok := RangePositionObj.Apply2(self.Idndef()).Unpack(); ok {
		return []*SemanticHighlight{NewSemanticHighlight(sp, o.TokenType(self), rt.Prepend(TokenModifier.Definition(), o.TokenModifiers(self)))}
	}
	return nil
}

func (*PLspDeclarationT) Hint(self silver.PDeclarationInner) string {
	if d, ok := self.(*silver.PFieldDecl); ok {
		noF := rt.EmptyPF[silver.PNode, string]()
		field := d.Decl().Map(func(f *silver.PFields) *silver.PReserved { return f.Field() }).
			GetOrElse(func() *silver.PReserved { return silver.PReservedObj.Implied(silver.FieldObj) })
		return fmt.Sprintf("%s %s", field.Pretty(noF), self.Pretty(noF))
	}
	// Omit all braced things when printing the declaration as `{ ... }`
	return self.Pretty(func(n silver.PNode) (string, bool) {
		if g, ok := n.(parseAstLspGrouped); ok {
			_, isL := g.L().Rs().(*silver.LBraceT)
			_, isR := g.R().Rs().(*silver.RBraceT)
			if isL && isR {
				return "{ ... }", true
			}
		}
		return "", false
	})
}

func (*PLspDeclarationT) Documentation(self silver.PDeclarationInner) rt.Option[string] {
	if d, ok := self.(silver.PAnnotated); ok {
		docs := rt.Map1(
			rt.Filter(d.Annotations(), func(a *silver.PAnnotation) bool { return a.Key().Str() == "doc" }),
			func(a *silver.PAnnotation) string {
				return rt.MkString(rt.Map1(a.Values().Inner().ToSeq(), func(s *silver.PStringLiteral) *silver.PRawString { return s.Grouped().Inner() }), "", "\n", "")
			})
		if len(docs) == 0 {
			return rt.None[string]()
		}
		return rt.Some(rt.MkString(docs, "", "\n\n", ""))
	}
	return rt.None[string]()
}

func (o *PLspDeclarationT) GetHoverHints(self silver.PDeclaration) []*HoverHint {
	return o.IdndefRange(self).Map(func(ip *RangePosition) *HoverHint {
		return NewHoverHint(o.Hint(self), o.Documentation(self), RangePositionObj.Apply2(self), NewSelectionBoundScope(ip))
	}).ToSeq()
}

func (*PLspDeclarationT) DeclRange(self silver.PDeclarationInner) rt.Option[*RangePosition] {
	if n, ok := self.(*silver.PLetNestedScope); ok {
		return RangePositionObj.Apply2(n.OuterLet())
	}
	return RangePositionObj.Apply2(self)
}

func (*PLspDeclarationT) IdndefRange(self silver.PDeclarationInner) rt.Option[*RangePosition] {
	return RangePositionObj.Apply2(self.Idndef())
}

func (*PLspDeclarationT) Detail(self silver.PDeclarationInner) rt.Option[string] {
	if n, ok := self.(silver.PTypedDeclaration); ok {
		return rt.Some(n.Typ().Pretty(rt.EmptyPF[silver.PNode, string]()))
	}
	return rt.None[string]()
}

func (*PLspDeclarationT) SymbolKind(self silver.PDeclarationInner) *rt.EnumValue {
	switch self.(type) {
	case *silver.PFieldDecl:
		return SymbolKind.Property()
	case *silver.PTypeVarDecl:
		return SymbolKind.TypeParameter()
	case *silver.PLabel:
		return SymbolKind.Event()
	case *silver.PPredicate:
		return SymbolKind.Struct()
	case *silver.PDefine:
		return SymbolKind.Function()
	case *silver.PDomain:
		return SymbolKind.Interface()
	case *silver.PMethod:
		return SymbolKind.Method()
	case *silver.PLetNestedScope:
		return SymbolKind.Variable()
	case *silver.PAdt:
		return SymbolKind.Enum()
	case *silver.PAdtConstructor:
		return SymbolKind.EnumMember()

	case silver.PTypedVarDecl:
		return SymbolKind.Variable()
	case silver.PAnyFunction:
		return SymbolKind.Function()

	default:
		return SymbolKind.Null()
	}
}

func (o *PLspDeclarationT) Tags(self silver.PDeclarationInner) []*rt.EnumValue {
	if o.IsDeprecated(self) {
		return []*rt.EnumValue{SymbolTag.Deprecated()}
	}
	return nil
}

func (*PLspDeclarationT) IsDeprecated(self silver.PDeclarationInner) bool { return false }

func (o *PLspDeclarationT) GetSymbol(self silver.PDeclarationInner) rt.Option[*DocumentSymbol] {
	range_, okRange := o.DeclRange(self).Unpack()
	selectionRange, okSelection := o.IdndefRange(self).Unpack()
	if okRange && okSelection {
		return rt.Some(NewDocumentSymbol(self.Idndef().Pretty(rt.EmptyPF[silver.PNode, string]()), o.Detail(self), range_, selectionRange, o.SymbolKind(self), o.Tags(self), rt.None[*rt.Path](), HasDocumentSymbolObj.Apply(self)))
	}
	return rt.None[*DocumentSymbol]()
}

func (o *PLspDeclarationT) GetGotoDefinitions(self silver.PDeclaration) []*GotoDefinition {
	tp, okTp := o.DeclRange(self).Unpack()
	ip, okIp := o.IdndefRange(self).Unpack()
	if okTp && okIp {
		return []*GotoDefinition{NewGotoDefinition(tp, ip, NewSelectionBoundScope(ip))}
	}
	return nil
}

func (o *PLspDeclarationT) GetReferenceTos(self silver.PDeclaration) []*ReferenceTo {
	return o.IdndefRange(self).Map(func(ip *RangePosition) *ReferenceTo { return NewReferenceTo(ip, ip) }).ToSeq()
}

func (*PLspDeclarationT) CompletionScope(self silver.PDeclarationInner) rt.Map[SuggestionScope, int8] {
	at := func(scope SuggestionScope, priority int8) rt.Tuple2[SuggestionScope, int8] { return rt.T2(scope, priority) }
	switch d := self.(type) {
	case *silver.PLetNestedScope:
		return rt.MapOf(at(ExpressionScope, 0), at(StatementScope, -50))
	case *silver.PFieldDecl:
		return rt.MapOf(at(ExpressionScope, 0), at(StatementScope, -50))
	case *silver.PTypeVarDecl:
		return rt.MapOf(at(TypeScope, 0))
	case *silver.PLabel:
		return rt.MapOf(at(LabelScope, 0), at(StatementScope, -50))
	case *silver.PDefine:
		switch d.Inner().SeqnOrExp().(type) {
		case silver.PExp:
			return rt.MapOf(at(ExpressionScope, 0), at(TypeScope, 0), at(StatementScope, -50))
		case silver.PStmt:
			return rt.MapOf(at(StatementScope, 0))
		default:
			return rt.MapOf(at(MemberScope, -50))
		}
	case *silver.PDomain:
		return rt.MapOf(at(TypeScope, 0))
	case *silver.PMethod:
		return rt.MapOf(at(StatementScope, 0), at(ExpressionScope, -20))
	case *silver.PAdt:
		return rt.MapOf(at(TypeScope, 0))
	case *silver.PAdtConstructor:
		return rt.MapOf(at(ExpressionScope, 0), at(StatementScope, -50))

	case silver.PAnyFunction:
		return rt.MapOf(at(ExpressionScope, 0), at(StatementScope, -50))
	case silver.PTypedVarDecl:
		return rt.MapOf(at(ExpressionScope, 0), at(StatementScope, -50))

	default:
		return rt.EmptyMap[SuggestionScope, int8]()
	}
}

func (*PLspDeclarationT) CompletionKind(self silver.PDeclarationInner) *rt.EnumValue {
	switch self.(type) {
	case *silver.PLetNestedScope:
		return CompletionKind.Variable()
	case *silver.PFieldDecl:
		return CompletionKind.Property()
	case *silver.PTypeVarDecl:
		return CompletionKind.TypeParameter()
	case *silver.PLabel:
		return CompletionKind.Event()
	case *silver.PPredicate:
		return CompletionKind.Struct()
	case *silver.PDefine:
		return CompletionKind.Snippet()
	case *silver.PDomain:
		return CompletionKind.Interface()
	case *silver.PMethod:
		return CompletionKind.Method()
	case *silver.PAdt:
		return CompletionKind.Enum()
	case *silver.PAdtConstructor:
		return CompletionKind.EnumMember()

	case silver.PAnyFunction:
		return CompletionKind.Function()
	case silver.PTypedVarDecl:
		return CompletionKind.Variable()

	default:
		return CompletionKind.Unit()
	}
}

func (*PLspDeclarationT) CompletionChars(self silver.PDeclarationInner) rt.Option[rt.Map[rune, int8]] {
	switch self.(type) {
	case *silver.PFieldDecl:
		return rt.Some(rt.MapOf(rt.T2[rune, int8]('.', 50)))
	case *silver.PDomain:
		return rt.Some(rt.MapOf(rt.T2[rune, int8](':', 50)))
	case *silver.PTypeVarDecl:
		return rt.Some(rt.MapOf(rt.T2[rune, int8](':', 50)))
	default:
		return rt.None[rt.Map[rune, int8]]()
	}
}

func (*PLspDeclarationT) NewText(self silver.PDeclarationInner) rt.Option[rt.Tuple2[string, *rt.EnumValue]] {
	if d, ok := self.(silver.PCallable); ok {
		noF := rt.EmptyPF[silver.PNode, string]()
		args := rt.Map1(rt.ZipWithIndex(d.FormalArgs()), func(t rt.Tuple2[silver.PAnyFormalArgDecl, int]) string {
			i := t.F2
			if ad, ok := t.F1.(*silver.PFormalArgDecl); ok {
				return fmt.Sprintf("${%d:%s}", i+1, ad.Idndef().Pretty(noF))
			}
			return fmt.Sprintf("${%d:arg%d}", i+1, i+1)
		})
		return rt.Some(rt.T2(fmt.Sprintf("%s(%s)", d.Idndef().Pretty(noF), rt.MkString(args, "", ", ", "")), InsertTextFormat.Snippet()))
	}
	return rt.None[rt.Tuple2[string, *rt.EnumValue]]()
}

func (*PLspDeclarationT) TypeHint(self silver.PDeclarationInner) rt.Option[string] {
	if n, ok := self.(silver.PTypedDeclaration); ok {
		typ := n.Typ()
		pretty := typ.Pretty(rt.EmptyPF[silver.PNode, string]())
		if _, ok := typ.(*silver.PFunctionType); ok {
			return rt.Some(pretty)
		}
		return rt.Some(": " + pretty)
	}
	if n, ok := self.(*silver.PMethod); ok {
		onlyType := func(fa silver.PNode) (string, bool) {
			if fa, ok := fa.(silver.PTypedVarDecl); ok {
				return fa.Typ().Pretty(rt.EmptyPF[silver.PNode, string]()), true
			}
			return "", false
		}
		args := n.Args().Pretty(onlyType)
		rets := n.Returns().Map(func(r *silver.PMethodReturns) string { return r.Pretty(onlyType) }).GetOrElse(func() string { return "" })
		return rt.Some(args + rets)
	}
	return rt.None[string]()
}

func (*PLspDeclarationT) Description(self silver.PDeclarationInner) string {
	switch self.(type) {
	case *silver.PFormalArgDecl:
		return "Argument Binding"
	case *silver.PFormalReturnDecl:
		return "Return Variable"
	case *silver.PLogicalVarDecl:
		return "Logical Binding"
	case *silver.PLocalVarDecl:
		return "Local Variable"
	case *silver.PFieldDecl:
		return "Field"
	case *silver.PLetNestedScope:
		return "Let Binding"
	case *silver.PDefineParam:
		return "Macro Parameter"
	case *silver.PTypeVarDecl:
		return "Type Variable"
	case *silver.PLabel:
		return "Label"
	case *silver.PPredicate:
		return "Predicate"
	case *silver.PDefine:
		return "Macro"
	case *silver.PDomain:
		return "Domain"
	case *silver.PDomainFunction:
		return "Domain Function"
	case *silver.PMethod:
		return "Method"
	case *silver.PFunction:
		return "Function"
	case *silver.PAdt:
		return "Adt"
	case *silver.PAdtConstructor:
		return "Adt Constructor"
	default:
		return "Declaration"
	}
}

func (o *PLspDeclarationT) GetCompletionProposals(self silver.PDeclaration) []*CompletionProposal {
	return RangePositionObj.Apply2(self).Map(func(tp *RangePosition) *CompletionProposal {
		var encScope rt.Option[silver.PNode]
		switch self.(type) {
		case silver.PGlobalDeclaration:
			encScope = rt.None[silver.PNode]()
		case silver.PMemberDeclaration:
			encScope = rt.UpOption[silver.PNode](silver.PNode_GetAncestor[silver.PMember](self))
		case silver.PLocalDeclaration:
			encScope = rt.UpOption[silver.PNode](silver.PNode_GetAncestor[silver.PScope](self))
		default:
			panic(rt.NewMatchError(self))
		}
		rp := encScope.FlatMap(func(s silver.PNode) rt.Option[*RangePosition] { return RangePositionObj.Apply2(s) }).
			Map(func(sp *RangePosition) *RangePosition {
				if _, ok := self.(silver.PBackwardDeclaration); ok {
					return sp
				}
				return NewRangePosition(tp.File(), tp.Start(), sp.End_())
			})
		bound := NewSuggestionBound(rp, o.CompletionScope(self), o.CompletionChars(self))
		nt := o.NewText(self)
		format := nt.Map(func(t rt.Tuple2[string, *rt.EnumValue]) *rt.EnumValue { return t.F2 }).
			GetOrElse(func() *rt.EnumValue { return InsertTextFormat.PlainText() })
		return NewCompletionProposal(self.Idndef().Pretty(rt.EmptyPF[silver.PNode, string]()), o.CompletionKind(self), o.TypeHint(self), rt.Some(o.Description(self)),
			nt.Map(func(t rt.Tuple2[string, *rt.EnumValue]) string { return t.F1 }), format, nil, rt.None[string](), rt.None[string](), bound)
	}).ToSeq()
}

type PLspAnnotationT struct{ _ byte }

var PLspAnnotation = &PLspAnnotationT{}

func (*PLspAnnotationT) GetSemanticHighlights(self *silver.PAnnotation) []*SemanticHighlight {
	return RangePositionObj.Apply2(self.Key()).Map(func(rp *RangePosition) *SemanticHighlight {
		return NewSemanticHighlight(rp, TokenType.Decorator(), nil)
	}).ToSeq()
}

type PLspStringLiteralT struct{ _ byte }

var PLspStringLiteral = &PLspStringLiteralT{}

func (*PLspStringLiteralT) MultilineRangePositions(self *silver.PStringLiteral) []*RangePosition {
	return rt.FlatMap(RangePositionObj.Apply2(self.Grouped().Inner()).ToSeq(), func(rp *RangePosition) []*RangePosition {
		last := rp.Start()
		lines := rt.JavaSplit(self.Grouped().Inner().Str(), "\n")
		linesRp := rt.Map1(lines, func(line string) *RangePosition {
			delta := len(fileContentUTF16(line))
			end := last.DeltaColumn(delta).(silver.HasLineColumn)
			lineRp := NewRangePosition(rp.File(), last, end)
			last = silver.NewLineColumnPosition(last.Line()+1, 1)
			return lineRp
		})
		head, end := rt.Head(linesRp), rt.Last(linesRp)
		head.SetStart(head.Start().DeltaColumn(-len(fileContentUTF16(self.Grouped().L().Rs().(silver.PSymbol).Symbol()))).(silver.HasLineColumn))
		end.SetEnd_(end.End_().DeltaColumn(+len(fileContentUTF16(self.Grouped().R().Rs().(silver.PSymbol).Symbol()))).(silver.HasLineColumn))
		thisRp := RangePositionObj.Apply2(self).Get()
		rt.Assert(head.Start().Line() == thisRp.Start().Line(), func() string {
			return fmt.Sprintf("Multiline string literal range start line positions do not match up: %s vs %s", head, thisRp)
		})
		rt.Assert(head.Start().Column() == thisRp.Start().Column(), func() string {
			return fmt.Sprintf("Multiline string literal range start column positions do not match up: %s vs %s", head, thisRp)
		})
		rt.Assert(end.End_().Line() == thisRp.End_().Line(), func() string {
			return fmt.Sprintf("Multiline string literal range end line positions do not match up: %s vs %s", end, thisRp)
		})
		rt.Assert(end.End_().Column() == thisRp.End_().Column(), func() string {
			return fmt.Sprintf("Multiline string literal range end column positions do not match up: %s vs %s", end, thisRp)
		})
		return linesRp
	})
}

func (*PLspStringLiteralT) TokenType(self *silver.PStringLiteral) *rt.EnumValue {
	if silver.PNode_GetAncestor[*silver.PAnnotation](self).Exists(func(a *silver.PAnnotation) bool { return a.Key().Str() == "doc" }) {
		return TokenType.Comment()
	}
	return TokenType.String()
}

func (o *PLspStringLiteralT) GetSemanticHighlights(self *silver.PStringLiteral) []*SemanticHighlight {
	return rt.Map1(o.MultilineRangePositions(self), func(sp *RangePosition) *SemanticHighlight {
		return NewSemanticHighlight(sp, o.TokenType(self), nil)
	})
}

type DocumentationT struct{ _ byte }

var Documentation = &DocumentationT{}

func (*DocumentationT) Skip(rs silver.PReservedString) bool {
	if _, ok := rs.(silver.PSymbolLang); ok {
		return true
	}
	_, ok := rs.(silver.POperator)
	return ok
}

func (*DocumentationT) Apply(rs silver.PReservedString) rt.Option[string] {
	switch rs {
	case silver.ImportObj:
		return rt.Some(Import.Description())
	case silver.Define:
		return rt.Some(Macro.Description())
	case silver.FieldObj:
		return rt.Some(Field.Description())
	case silver.PKw_MethodObj:
		return rt.Some(Method.Description())
	case silver.PKw_FunctionObj:
		return rt.Some(Function.Description())
	case silver.FunctionD:
		return rt.Some(DomainFunction.Description())
	case silver.PredicateObj:
		return rt.Some(Predicate.Description())
	case silver.PKw_DomainObj:
		return rt.Some(Domain.Description())
	case silver.Axiom:
		return rt.Some(DomainAxiom.Description())

	case silver.AssertObj:
		return rt.Some(Assert.Description())
	case silver.AssumeObj:
		return rt.Some(Assume.Description())
	case silver.ExhaleObj:
		return rt.Some(Exhale.Description())
	case silver.InhaleObj:
		return rt.Some(Inhale.Description())
	case silver.Var:
		return rt.Some(LocalVarDecl.Description())
	case silver.FoldObj:
		return rt.Some(Fold.Description())
	case silver.UnfoldObj:
		return rt.Some(Unfold.Description())
	case silver.New:
		return rt.Some(New.Description())
	case silver.PackageObj:
		return rt.Some(Package.Description())
	case silver.ApplyObj:
		return rt.Some(Apply.Description())

	case silver.OldObj:
		return rt.Some(Old.Description())
	default:
		return rt.None[string]()
	}
}
