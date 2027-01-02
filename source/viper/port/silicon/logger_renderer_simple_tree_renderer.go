// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/renderer/SimpleTreeRenderer.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
)

// SimpleTreeRenderer renders member logs as a simple indented tree.
type SimpleTreeRenderer struct{ _ byte }

// NewSimpleTreeRenderer constructs a SimpleTreeRenderer.
func NewSimpleTreeRenderer() *SimpleTreeRenderer { return &SimpleTreeRenderer{} }

func (*SimpleTreeRenderer) Is_Renderer() {}

func (r *SimpleTreeRenderer) Render(memberList []*MemberSymbExLog) string {
	res := ""
	for _, m := range memberList {
		res = res + r.RenderMember(m) + "\n"
	}
	return res
}

func (r *SimpleTreeRenderer) RenderMember(member *MemberSymbExLog) string {
	// val filteredLog = filterEmptyScopes(member.log)
	return r.toSimpleTree(member.Log(), 0, 0)
}

// toSimpleTree renders the records of a member log; minN specifies the minimal indentation level;
// this is necessary to ignore certain close scope records on a branch in order records on the branch
// have a higher indentation level than the branch indicator.
func (r *SimpleTreeRenderer) toSimpleTree(log []SymbolicRecord, minN int, n int) string {
	res := ""
	indentLevel := n
	for _, record := range log {
		switch rec := record.(type) {
		case *OpenScopeRecord:
			indentLevel = int(int32(indentLevel)+1)
		case *CloseScopeRecord:
			indentLevel = maxInt(minN, int(int32(indentLevel)-1))
		case *BranchingRecord:
			res = res + r.toSimpleTree3(rec, minN, indentLevel)
		case *JoiningRecord:
			res = res + r.toSimpleTree4(rec, minN, indentLevel)
		case DataRecord:
			res = res + r.toSimpleTree2(rec, minN, indentLevel)
  default: panic(rt.NewMatchError(record))
		}
	}
	return res
}

func (r *SimpleTreeRenderer) getIndent(indentLevel int) string {
	return strings.Repeat("  ", max(0, int(int32(indentLevel))))
}

func (r *SimpleTreeRenderer) toSimpleTree2(dr DataRecord, minN int, n int) string {
	indent := r.getIndent(n)
	return fmt.Sprintf("%s%s\n", indent, dr.String())
}

func (r *SimpleTreeRenderer) toSimpleTree3(br *BranchingRecord, minN int, n int) string {
	indent := r.getIndent(n)
	res := ""
	branches := br.GetBranches()
	for branchIndex := 0; branchIndex < len(branches); branchIndex++ {
		if len(branches) <= 2 && br.Condition().IsDefined() {
			var condition string
			if branchIndex == 0 {
				condition = rt.Str(br.Condition().Get())
			} else {
				condition = NotObj.Apply(br.Condition().Get()).String()
			}
			res = fmt.Sprintf("%s%sBranch %s:\n", res, indent, condition)
		} else {
			res = fmt.Sprintf("%s%sBranch %d:\n", res, indent, branchIndex+1)
		}
		branch := branches[branchIndex]
		if br.IsReachable(branchIndex) {
			res = fmt.Sprintf("%s%scomment: Reachable\n", res, r.getIndent(n+1))
			res = res + r.toSimpleTree(branch, n+1, n+1)
		} else {
			res = fmt.Sprintf("%s%scomment: Unreachable\n", res, r.getIndent(n+1))
		}
	}
	return res
}

func (r *SimpleTreeRenderer) toSimpleTree4(jr *JoiningRecord, minN int, n int) string {
	return fmt.Sprintf("%sJoin\n", r.getIndent(n))
}

// maxInt is Math.max for ints.
func maxInt(a, b int) int {
	if a > b {
		return a
	}
	return b
}
