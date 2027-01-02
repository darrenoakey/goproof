// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/util/Comments.scala.
package util

import (
	"strings"
	"unicode/utf16"

	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// SectionMarker identifies one of the three original section positions.
type SectionMarker interface {
	String() string
	isSectionMarker()
}

type sectionMarkerBegin struct{}
type sectionMarkerMid struct{}
type sectionMarkerEnd struct{}

func (sectionMarkerBegin) isSectionMarker() {}
func (sectionMarkerMid) isSectionMarker()   {}
func (sectionMarkerEnd) isSectionMarker()   {}

func (sectionMarkerBegin) String() string { return "BEGIN" }
func (sectionMarkerMid) String() string   { return "MID" }
func (sectionMarkerEnd) String() string   { return "END" }

// The original Begin, Mid and End case objects.
var (
	SectionMarkerBegin = sectionMarkerBegin{}
	SectionMarkerMid   = sectionMarkerMid{}
	SectionMarkerEnd   = sectionMarkerEnd{}
)

// SectionComment returns the empty statement sequence carrying a section marker.
func SectionComment(section string, marker SectionMarker) *vpr.Seqn {
	const pattern = "-"
	const rep = 7
	const span = 33
	prefix := strings.Repeat(pattern, rep) + " " + section + " " + rt.Str(marker)
	// Scala measures the prefix using String.length (UTF-16 code units),
	// and StringOps.* yields the empty string when its count is nonpositive.
	comment := prefix + " " + strings.Repeat(pattern, max(0, span-len(utf16.Encode([]rune(prefix)))-1))
	info := vpr.NewSimpleInfo([]string{"", comment, ""})
	return vpr.NewSeqn([]vpr.Stmt{}, []vpr.Declaration{}, vpr.NoPosition, info, vpr.NoTrafos)
}

// SurroundWithSectionComments is the single-statement overload.
func SurroundWithSectionComments(sectionName string, statement vpr.Stmt) vpr.Stmt {
	return SurroundWithSectionCommentsSeq(sectionName, []vpr.Stmt{statement})
}

// SurroundWithSectionCommentsSeq wraps a sequence in begin and end comments.
func SurroundWithSectionCommentsSeq(sectionName string, statements []vpr.Stmt) vpr.Stmt {
	ss := append([]vpr.Stmt{SectionComment(sectionName, SectionMarkerBegin)}, statements...)
	ss = append(ss, SectionComment(sectionName, SectionMarkerEnd))
	return vpr.NewSeqn(ss, []vpr.Declaration{}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// PrependComment puts a comment sequence before the statement.
func PrependComment(comment string, statement vpr.Stmt) *vpr.Seqn {
	// TODO: figure out how to properly do multiline comments.
	var commentedComment strings.Builder
	for idx, line := range rt.LinesWithSeparators(comment) {
		if idx != 0 {
			commentedComment.WriteString("// ")
		}
		commentedComment.WriteString(line)
	}
	info := vpr.NewSimpleInfo([]string{"", commentedComment.String()})
	return vpr.NewSeqn([]vpr.Stmt{
		vpr.NewSeqn([]vpr.Stmt{}, []vpr.Declaration{}, vpr.NoPosition, info, vpr.NoTrafos),
		statement,
	}, []vpr.Declaration{}, vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos)
}

// BlankLine is the sequence carrying one empty comment.
var BlankLine = vpr.NewSeqn(
	[]vpr.Stmt{}, []vpr.Declaration{}, vpr.NoPosition, vpr.NewSimpleInfo([]string{""}), vpr.NoTrafos,
)
