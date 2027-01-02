// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/file/SignatureHelp.scala

package server

import (
	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/rt"
)

// fileContentFindBefore is `content.iterBackward(from).drop(1).takeWhile(_._2 != stop).find { case (c, _) => p(c) }`;
// a nil stop means that there is no `takeWhile`.
func fileContentFindBefore(content *FileContent, from *LSPPosition, stop *LSPPosition, p func(rune) bool) rt.Option[rt.Tuple2[rune, *LSPPosition]] {
	it := content.IterBackward(from)
	if it.HasNext() {
		it.Next()
	}
	for it.HasNext() {
		next := it.Next()
		if stop != nil && *next.F2 == *stop {
			break
		}
		if p(next.F1) {
			return rt.Some(next)
		}
	}
	return rt.None[rt.Tuple2[rune, *LSPPosition]]()
}

type File_SignatureHelp_SignatureHelp interface {
	ProjectAware
	Is_File_SignatureHelp_SignatureHelp()
	OldSignatureHelpStart() rt.Option[*LSPPosition]
	SetOldSignatureHelpStart(v rt.Option[*LSPPosition])
	GetSignatureHelp(uri string, pos *LSPPosition, isRetrigger bool) rt.Option[*lsp4j.SignatureHelp]
}

// File_SignatureHelp_SignatureHelpMixin is the state of the trait. Its zero value is the initial state.
type File_SignatureHelp_SignatureHelpMixin struct {
	oldSignatureHelpStart rt.Option[*LSPPosition]
}

func (*File_SignatureHelp_SignatureHelpMixin) Is_File_SignatureHelp_SignatureHelp() {}
func (s *File_SignatureHelp_SignatureHelpMixin) OldSignatureHelpStart() rt.Option[*LSPPosition] {
	return s.oldSignatureHelpStart
}
func (s *File_SignatureHelp_SignatureHelpMixin) SetOldSignatureHelpStart(v rt.Option[*LSPPosition]) {
	s.oldSignatureHelpStart = v
}

func File_SignatureHelp_SignatureHelp_GetSignatureHelp(self File_SignatureHelp_SignatureHelp, uri string, pos *LSPPosition, isRetrigger bool) rt.Option[*lsp4j.SignatureHelp] {
	startOpt := rt.None[*LSPPosition]()
	if isRetrigger {
		startOpt = self.OldSignatureHelpStart()
	}
	start := startOpt.GetOrElse(func() *LSPPosition { return &LSPPosition{pos.Line, 0} })
	if Common.ComparePosition(start, pos) >= 0 {
		self.SetOldSignatureHelpStart(rt.None[*LSPPosition]())
		return rt.None[*lsp4j.SignatureHelp]()
	}
	signatureHelps := rt.NewBuffer[*lsp4j.SignatureInformation]()
	m := self.GetInProject(uri)
	closeBracketCount := 0
	commaCount := 0
	isDelimiter := func(c rune) bool { return c == ',' || c == '(' || c == ')' }
	currPos := fileContentFindBefore(m.Content(), pos, start, isDelimiter)
	for currPos.IsDefined() {
		c, p := currPos.Get().F1, currPos.Get().F2
		switch {
		case c == ',' && closeBracketCount == 0:
			commaCount += 1
		case c == ')':
			closeBracketCount += 1
		case c == '(' && closeBracketCount > 0:
			closeBracketCount -= 1
		case c == '(':
			identEnd := fileContentFindBefore(m.Content(), p, start, func(c rune) bool { return c != ' ' && c != '\n' })
			if end, ok := identEnd.Unpack(); ok {
				if i, ok := m.Content().GetIdentAtPos(end.F2).Unpack(); ok {
					p = i.F2.Start
					sh := self.GetSignatureHelpProject(uri, i.F1, i.F2.Start, i.F2)
					for _, s := range sh {
						s.SetActiveParameter(commaCount)
					}
					signatureHelps.Append(sh...)
				}
			}
			commaCount = 0
		default:
		}
		currPos = fileContentFindBefore(m.Content(), p, start, isDelimiter)
	}
	if signatureHelps.Len() > 0 {
		self.SetOldSignatureHelpStart(rt.Some(start))
		return rt.Some(lsp4j.NewSignatureHelp(rt.Reverse(signatureHelps.ToSeq()), signatureHelps.Len()-1, 0))
	}
	return rt.None[*lsp4j.SignatureHelp]()
}
