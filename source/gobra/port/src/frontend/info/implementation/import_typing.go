// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ImportTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Translation of the ImportTyping self-type trait; attributes live on TypeInfoImpl.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/sourcebase"
)

// WellDefImport mirrors ImportTyping.wellDefImport. The qualifier diagnostic is intentionally
// retained for the postprocessing-invalid implicit-qualified form.
func (t *TypeInfoImpl) wellDefImport(imp ast.PImport) []sourcebase.Message {
	var qualifierMsgs []sourcebase.Message
	switch n := imp.(type) {
	case *ast.PExplicitQualifiedImport, *ast.PUnqualifiedImport:
		qualifierMsgs = sourcebase.NoMessages()
	case *ast.PImplicitQualifiedImport:
		qualifierMsgs = sourcebase.MessageOf(n, "Explicit qualifier could not be derived", sourcebase.Error, true)
	}
	preHasOldExps := t.hasOldExpression(imp.ImportPres().Values())
	value, enabled := t.config.EnableExperimentalFriendClauses()
	importPresAllowed := sourcebase.ErrorMessage(imp, "Import preconditions are disallowed by default. Pass the flag --experimentalFriendClauses to allow it. This feature may change in the future.", (!enabled || !value) && imp.ImportPres().Len() > 0)
	return append(append(qualifierMsgs, preHasOldExps...), importPresAllowed...)
}

// hasOldExpression mirrors ProgramTyping's shared check over all descendants of each expression.
func (t *TypeInfoImpl) hasOldExpression(posts []ast.PExpression) []sourcebase.Message {
	var out []sourcebase.Message
	for _, n := range posts {
		hasOld := false
		for _, child := range t.allChildren(n) {
			if _, ok := child.(*ast.POld); ok {
				hasOld = true
				break
			}
		}
		out = append(out, sourcebase.ErrorMessage(n, "'old' expressions cannot occur in import-preconditions, friend clause assertions, and package invariants", hasOld)...)
	}
	return out
}
