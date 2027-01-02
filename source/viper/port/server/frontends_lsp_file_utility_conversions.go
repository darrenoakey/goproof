// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/utility/Conversions.scala

package server

import (
	"fmt"
	"math"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
)

type Translates[T, U, I any] interface {
	Is_Translates()
	Translate(t T, i I) U
	Translate2(t []T, i I, log *logging.Logger) []U
}

// Translates_Translate2 is the concrete sequence overload of Translates.translate.
func Translates_Translate2[T, U, I any](self Translates[T, U, I], t []T, i I, _ *logging.Logger) []U {
	return rt.Map1(t, func(x T) U { return self.Translate(x, i) })
}

// boundRangeKey is the tuple (Option[lsp4j.Position], Option[(String, lsp4j.Range)], Boolean).
type boundRangeKey = rt.Tuple3[rt.Option[*LSPPosition], rt.Option[rt.Tuple2[string, *LSPRange]], bool]

// suggestableKey is the tuple (lsp.SuggestionScope, Option[lsp4j.Position], Char).
type suggestableKey = rt.Tuple3[SuggestionScope, rt.Option[*LSPPosition], rune]

func conversionsToRange(p *RangePosition) *LSPRange { return Common.ToRange(p) }
func conversionsKeywordRange(k rt.Tuple2[string, *LSPRange]) *LSPRange { return k.F2 }

type CodeLensTranslatorT struct{ _ byte }

var CodeLensTranslator = &CodeLensTranslatorT{}

func (*CodeLensTranslatorT) Is_Translates()         {}
func (*CodeLensTranslatorT) ProductPrefix() string  { return "CodeLensTranslator" }
func (*CodeLensTranslatorT) ProductElements() []any { return nil }
func (*CodeLensTranslatorT) Translate(lens *CodeLens, i struct{}) *lsp4j.CodeLens {
	range_ := Common.ToRange(lens.Range())
	command := lsp4j.NewCommand(lens.Command(), "")
	return lsp4j.NewCodeLens(range_, command, nil)
}
func (x *CodeLensTranslatorT) Translate2(t []*CodeLens, i struct{}, log *logging.Logger) []*lsp4j.CodeLens {
	return Translates_Translate2[*CodeLens, *lsp4j.CodeLens, struct{}](x, t, i, log)
}

type DiagnosticTranslatorT struct{ _ byte }

var DiagnosticTranslator = &DiagnosticTranslatorT{}

func (*DiagnosticTranslatorT) Is_Translates()         {}
func (*DiagnosticTranslatorT) ProductPrefix() string  { return "DiagnosticTranslator" }
func (*DiagnosticTranslatorT) ProductElements() []any { return nil }
func (*DiagnosticTranslatorT) Translate(diag *Diagnostic, i struct{}) *lsp4j.Diagnostic {
	range_ := Common.ToRange(diag.Position())
	return lsp4j.NewDiagnostic(range_, diag.Message(), diag.Severity(), "viper")
}
func (x *DiagnosticTranslatorT) Translate2(t []*Diagnostic, i struct{}, log *logging.Logger) []*lsp4j.Diagnostic {
	return Translates_Translate2[*Diagnostic, *lsp4j.Diagnostic, struct{}](x, t, i, log)
}

type DocumentSymbolTranslatorT struct{ _ byte }

var DocumentSymbolTranslator = &DocumentSymbolTranslatorT{}

func (*DocumentSymbolTranslatorT) Is_Translates()         {}
func (*DocumentSymbolTranslatorT) ProductPrefix() string  { return "DocumentSymbolTranslator" }
func (*DocumentSymbolTranslatorT) ProductElements() []any { return nil }
func (x *DocumentSymbolTranslatorT) Translate(symbol *DocumentSymbol, i struct{}) *lsp4j.DocumentSymbol {
	range_ := Common.ToRange(symbol.Range())
	selectionRange := Common.ToRange(symbol.SelectionRange())
	kind := lsp4j.SymbolKind_ForValue(symbol.Kind().Id())
	// Scala passes `null` for a missing detail; None is that null here.
	detail := symbol.Detail()
	children := rt.Map1(symbol.Children(), func(c *DocumentSymbol) *lsp4j.DocumentSymbol { return x.Translate(c, i) })
	// Document symbols can only have a range within the current file, but imo it's nice to display
	// the imported symbols as well. So show these under the same range as the import statement (fixedRange).
	// val importedChildren = symbol.imports.toSeq.flatMap(i =>
	//   coordinator.getSymbolsForFile(i.toUri().toString(), Some(selectionRange))
	// )
	// val allChildren = (children ++ importedChildren).asJava
	return lsp4j.NewDocumentSymbol(symbol.Name(), kind, range_, selectionRange, detail, children)
}
func (x *DocumentSymbolTranslatorT) Translate2(t []*DocumentSymbol, i struct{}, log *logging.Logger) []*lsp4j.DocumentSymbol {
	return Translates_Translate2[*DocumentSymbol, *lsp4j.DocumentSymbol, struct{}](x, t, i, log)
}

type FoldingRangeTranslatorT struct{ _ byte }

var FoldingRangeTranslator = &FoldingRangeTranslatorT{}

func (*FoldingRangeTranslatorT) Is_Translates()         {}
func (*FoldingRangeTranslatorT) ProductPrefix() string  { return "FoldingRangeTranslator" }
func (*FoldingRangeTranslatorT) ProductElements() []any { return nil }
func (*FoldingRangeTranslatorT) Translate(fold *FoldingRange, i struct{}) *lsp4j.FoldingRange {
	range_ := Common.ToRange(fold.Range())
	fr := lsp4j.NewFoldingRange(range_.Start.Line, range_.End.Line)
	if !fold.IgnoreStartColumn() {
		fr.SetStartCharacter(range_.Start.Character)
	}
	if !fold.IgnoreEndColumn() {
		fr.SetEndCharacter(range_.End.Character - 1)
	}
	fr.SetKind(fold.Kind())
	return fr
}
func (x *FoldingRangeTranslatorT) Translate2(t []*FoldingRange, i struct{}, log *logging.Logger) []*lsp4j.FoldingRange {
	return Translates_Translate2[*FoldingRange, *lsp4j.FoldingRange, struct{}](x, t, i, log)
}

type GotoDefinitionTranslatorT struct{ _ byte }

var GotoDefinitionTranslator = &GotoDefinitionTranslatorT{}

func (*GotoDefinitionTranslatorT) Is_Translates()         {}
func (*GotoDefinitionTranslatorT) ProductPrefix() string  { return "GotoDefinitionTranslator" }
func (*GotoDefinitionTranslatorT) ProductElements() []any { return nil }
func (*GotoDefinitionTranslatorT) Translate(goto_ *GotoDefinition, i boundRangeKey) *lsp4j.LocationLink {
	range_ := Common.ToRange(goto_.Target())
	targetRange := Common.ToRange(goto_.TargetSelection())
	// Origin range:
	keywordSelectRange := i.F2.Map(conversionsKeywordRange)
	selectionBoundRange := rt.HeadOption(goto_.Bound().RangePositions()).Map(conversionsToRange)
	originRange := keywordSelectRange.OrElse(func() rt.Option[*LSPRange] { return selectionBoundRange }).GetOrNil()
	return lsp4j.NewLocationLink(commonPathToUri(goto_.Target().File()), range_, targetRange, originRange)
}
func (x *GotoDefinitionTranslatorT) Translate2(t []*GotoDefinition, i boundRangeKey, log *logging.Logger) []*lsp4j.LocationLink {
	return Translates_Translate2[*GotoDefinition, *lsp4j.LocationLink, boundRangeKey](x, t, i, log)
}

type HoverHintTranslatorT struct{ _ byte }

var HoverHintTranslator = &HoverHintTranslatorT{}

func (*HoverHintTranslatorT) Is_Translates()         {}
func (*HoverHintTranslatorT) ProductPrefix() string  { return "HoverHintTranslator" }
func (*HoverHintTranslatorT) ProductElements() []any { return nil }
func (*HoverHintTranslatorT) Translate(hh *HoverHint, i boundRangeKey) *lsp4j.Hover {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*HoverHintTranslatorT) Translate2(hhs []*HoverHint, i boundRangeKey, log *logging.Logger) []*lsp4j.Hover {
	if len(hhs) == 0 {
		return nil
	}
	hoverStr := rt.MkString(rt.Map1(hhs, func(h *HoverHint) string {
		documentation := h.Documentation().Map(func(d string) string { return "\n" + d }).GetOrElse(func() string { return "" })
		return fmt.Sprintf("```\n%s\n```%s", h.Hint(), documentation)
	}), "", "\n\n---\n\n", "")
	// Origin range:
	highlightRange := hhs[0].Highlight().Map(conversionsToRange)
	keywordSelectRange := i.F2.Map(conversionsKeywordRange)
	selectionBoundRange := rt.HeadOption(hhs[0].Bound().RangePositions()).Map(conversionsToRange)
	range_ := highlightRange.
		OrElse(func() rt.Option[*LSPRange] { return keywordSelectRange }).
		OrElse(func() rt.Option[*LSPRange] { return selectionBoundRange }).GetOrNil()
	hover := lsp4j.NewHover(lsp4j.NewMarkupContent("markdown", hoverStr), range_)
	// TODO: return non-seq
	return []*lsp4j.Hover{hover}
}

type InlayHintTranslatorT struct{ _ byte }

var InlayHintTranslator = &InlayHintTranslatorT{}

func (*InlayHintTranslatorT) Is_Translates()         {}
func (*InlayHintTranslatorT) ProductPrefix() string  { return "InlayHintTranslator" }
func (*InlayHintTranslatorT) ProductElements() []any { return nil }
func (*InlayHintTranslatorT) Translate(inlay *InlayHint, i struct{}) *lsp4j.InlayHint {
	start := Common.ToPosition(inlay.Position().Start())
	labelParts := rt.Map1(inlay.Label(), func(label *InlayHintLabelPart) *lsp4j.InlayHintLabelPart {
		labelPart := lsp4j.NewInlayHintLabelPart(label.Value())
		label.Tooltip().Foreach(func(tooltip string) {
			labelPart.SetTooltip(rt.Right[string](lsp4j.NewMarkupContent("markdown", tooltip)))
		})
		label.Location().Foreach(func(location *RangePosition) { labelPart.SetLocation(Common.ToLocation(location)) })
		return labelPart
	})
	label := rt.Right[string](labelParts)
	ih := lsp4j.NewInlayHint(start, label)
	inlay.Kind().Foreach(func(k *rt.EnumValue) { ih.SetKind(lsp4j.InlayHintKind_ForValue(k.Id())) })
	ih.SetPaddingLeft(inlay.PaddingLeft())
	ih.SetPaddingRight(inlay.PaddingRight())
	return ih
}
func (x *InlayHintTranslatorT) Translate2(t []*InlayHint, i struct{}, log *logging.Logger) []*lsp4j.InlayHint {
	return Translates_Translate2[*InlayHint, *lsp4j.InlayHint, struct{}](x, t, i, log)
}

type SemanticHighlightTranslatorT struct{ _ byte }

var SemanticHighlightTranslator = &SemanticHighlightTranslatorT{}

func (*SemanticHighlightTranslatorT) Is_Translates()         {}
func (*SemanticHighlightTranslatorT) ProductPrefix() string  { return "SemanticHighlightTranslator" }
func (*SemanticHighlightTranslatorT) ProductElements() []any { return nil }
func (*SemanticHighlightTranslatorT) Translate(token *SemanticHighlight, i struct{}) *Lsp4jSemanticHighlight {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*SemanticHighlightTranslatorT) Translate2(tokens []*SemanticHighlight, i struct{}, log *logging.Logger) []*Lsp4jSemanticHighlight {
	sorted := rt.SortWith(tokens, func(a, b *SemanticHighlight) bool {
		aStart, bStart := a.Pos().Start(), b.Pos().Start()
		if aStart.Line() != bStart.Line() {
			return aStart.Line() < bStart.Line()
		}
		return aStart.Column() < bStart.Column()
	})
	prev := &LSPPosition{0, 0}
	var result []*Lsp4jSemanticHighlight
	for _, t := range sorted {
		pos, typ, modifiers := t.Pos(), t.TokenType(), t.TokenModifier()
		start := Common.ToPosition(pos.Start())
		if pos.Start().Line() != pos.End_().Line() {
			log.Error(fmt.Sprintf("Multiline semantic tokens are not supported: %s.", rt.Str(t)))
		} else if start.Line <= prev.Line && start.Character < prev.Character {
			log.Error(fmt.Sprintf("Overlapping semantic tokens are not supported: %s.", rt.Str(t)))
		} else {
			if start.Line != prev.Line {
				prev.Character = 0
			}
			length := pos.End_().Column() - pos.Start().Column()
			line, column := start.Line-prev.Line, start.Character-prev.Character
			prev.Line = prev.Line + line
			prev.Character = prev.Character + column

			mod := rt.FoldLeft(modifiers, 0, func(acc int, m *rt.EnumValue) int { return acc | (1 << m.Id()) })
			result = append(result, NewLsp4jSemanticHighlight(line, column, length, typ.Id(), mod))
		}
	}
	return result
}

type SignatureHelpTranslatorT struct{ _ byte }

var SignatureHelpTranslator = &SignatureHelpTranslatorT{}

func (*SignatureHelpTranslatorT) Is_Translates()         {}
func (*SignatureHelpTranslatorT) ProductPrefix() string  { return "SignatureHelpTranslator" }
func (*SignatureHelpTranslatorT) ProductElements() []any { return nil }
func (*SignatureHelpTranslatorT) Translate(sh *SignatureHelp_SignatureHelp, i boundRangeKey) *lsp4j.SignatureInformation {
	label := rt.MkString(rt.Map1(sh.Help(), (*SignatureHelpPart).Text), "", "", "")
	si := lsp4j.NewSignatureInformation(label)
	sh.Documentation().Foreach(func(d string) {
		si.SetDocumentation(rt.Right[string](lsp4j.NewMarkupContent("markdown", d)))
	})
	parameters := []*lsp4j.ParameterInformation{}
	offset := 0
	for _, h := range sh.Help() {
		// Java strings count UTF-16 code units.
		length := len(fileContentUTF16(h.Text()))
		if h.IsArgument() {
			pi := lsp4j.NewParameterInformation()
			pos := rt.T2(offset, offset+length)
			pi.SetLabel(rt.Right[string](pos))
			h.Documentation().Foreach(func(d string) {
				pi.SetDocumentation(rt.Right[string](lsp4j.NewMarkupContent("markdown", d)))
			})
			parameters = append(parameters, pi)
		}
		offset += length
	}
	si.SetParameters(parameters)
	return si
}
func (x *SignatureHelpTranslatorT) Translate2(t []*SignatureHelp_SignatureHelp, i boundRangeKey, log *logging.Logger) []*lsp4j.SignatureInformation {
	return Translates_Translate2[*SignatureHelp_SignatureHelp, *lsp4j.SignatureInformation, boundRangeKey](x, t, i, log)
}

type FindReferencesTranslatorT struct{ _ byte }

var FindReferencesTranslator = &FindReferencesTranslatorT{}

func (*FindReferencesTranslatorT) Is_Translates()         {}
func (*FindReferencesTranslatorT) ProductPrefix() string  { return "FindReferencesTranslator" }
func (*FindReferencesTranslatorT) ProductElements() []any { return nil }
func (*FindReferencesTranslatorT) Translate(fr *FindReferences, i boundRangeKey) *LSPLocation {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*FindReferencesTranslatorT) Translate2(frs []*FindReferences, i boundRangeKey, log *logging.Logger) []*LSPLocation {
	return rt.FlatMap(frs, func(fr *FindReferences) []*LSPLocation {
		return rt.Map1(fr.References(), func(p *RangePosition) *LSPLocation { return Common.ToLocation(p) })
	})
}

type CompletionProposalTranslatorT struct{ _ byte }

var CompletionProposalTranslator = &CompletionProposalTranslatorT{}

func (*CompletionProposalTranslatorT) Is_Translates()         {}
func (*CompletionProposalTranslatorT) ProductPrefix() string  { return "CompletionProposalTranslator" }
func (*CompletionProposalTranslatorT) ProductElements() []any { return nil }
func (*CompletionProposalTranslatorT) Translate(cp *CompletionProposal, i suggestableKey) *lsp4j.CompletionItem {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*CompletionProposalTranslatorT) Translate2(cps []*CompletionProposal, i suggestableKey, log *logging.Logger) []*lsp4j.CompletionItem {
	scope, char := i.F1, i.F3
	toAlphOrder := func(i int) string {
		rt.Assert(i >= 0, nil)
		s := fmt.Sprintf("%d", i)
		return string(rune(len(s))) + s
	}
	minByte := func() int8 { return math.MinInt8 }
	// var group = 0
	return rt.Map1(cps, func(cp *CompletionProposal) *lsp4j.CompletionItem {
		// while (group < i._1.length && i._1(group) != cp.bound.scope) group += 1
		ci := lsp4j.NewCompletionItem(cp.Label())
		detail := lsp4j.NewCompletionItemLabelDetails()
		cp.Detail().Foreach(func(d string) { detail.SetDetail(d) })
		cp.Description().Foreach(func(d string) { detail.SetDescription(d) })
		ci.SetLabelDetails(detail)
		cp.DocumentationTitle().Foreach(func(d string) { ci.SetDetail(d) })
		cp.Documentation().Foreach(func(d string) {
			ci.SetDocumentation(rt.Right[string](lsp4j.NewMarkupContent("markdown", d)))
		})
		ci.SetKind(lsp4j.CompletionItemKind_ForValue(cp.Kind().Id()))
		ci.SetInsertTextFormat(lsp4j.InsertTextFormat_ForValue(cp.InsertTextFormat().Id()))
		ci.SetTags(rt.Map1(cp.Tags(), func(t *rt.EnumValue) lsp4j.CompletionItemTag {
			return lsp4j.CompletionItemTag_ForValue(t.Id())
		}))
		scopeOrder := cp.SuggestionBound().Scope().GetOrElse(scope, minByte)
		charOrder := cp.SuggestionBound().Starting().
			FlatMap(func(m rt.Map[rune, int8]) rt.Option[int8] { return m.Get(char) }).GetOrElse(minByte)
		// A lower order means a higher priority, thus we use `-order` here.
		sortOrder := toAlphOrder(math.MaxInt8 - int(max(scopeOrder, charOrder)))
		ci.SetSortText(sortOrder)
		ci.SetInsertText(cp.NewText().GetOrElse(cp.Label))
		return ci
	})
}

type SuggestionScopeRangeTranslatorT struct{ _ byte }

var SuggestionScopeRangeTranslator = &SuggestionScopeRangeTranslatorT{}

func (*SuggestionScopeRangeTranslatorT) Is_Translates()         {}
func (*SuggestionScopeRangeTranslatorT) ProductPrefix() string  { return "SuggestionScopeRangeTranslator" }
func (*SuggestionScopeRangeTranslatorT) ProductElements() []any { return nil }
func (*SuggestionScopeRangeTranslatorT) Translate(ssr *SuggestionScopeRange, i boundRangeKey) SuggestionScope {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}
func (*SuggestionScopeRangeTranslatorT) Translate2(ssrs []*SuggestionScopeRange, i boundRangeKey, log *logging.Logger) []SuggestionScope {
	ordering := func(ssr *SuggestionScopeRange) (int, int) {
		start, end := ssr.Range().Start(), ssr.Range().End_()
		return end.Line() - start.Line(), end.Column() - start.Column()
	}
	// minByOption keeps the first of several minimal elements.
	var min_ SuggestionScope = MemberScope
	bestLine, bestColumn := 0, 0
	for n, ssr := range ssrs {
		line, column := ordering(ssr)
		if n == 0 || line < bestLine || (line == bestLine && column < bestColumn) {
			min_, bestLine, bestColumn = ssr.Scope(), line, column
		}
	}
	return []SuggestionScope{min_}
}
