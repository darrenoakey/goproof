// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/InfoDebugPrettyPrinter.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
//
// Source-only, not compiled. The superclass, class DefaultPrettyPrinter of ast/frontend/PrettyPrinter.scala,
// is ast.DefaultPrettyPrinterBase. It calls ShowId through the printer passed to its constructor, because
// Go embedding does not dispatch to overrides.
package info

import (
	"fmt"
	"reflect"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

// InfoDebugPrettyPrinter mirrors `class InfoDebugPrettyPrinter(val info: TypeInfoImpl)
// extends DefaultPrettyPrinter`. Format is inherited from the embedded superclass.
type InfoDebugPrettyPrinter struct {
	*ast.DefaultPrettyPrinterBase
	info TypeInfo
	scopedRegular func(ast.PIdnNode) st.Regular
}

// NewInfoDebugPrettyPrinter mirrors the Scala constructor. The parameter is TypeInfo, which
// declares the only member used (Regular), because package implementation imports this
// package and so *implementation.TypeInfoImpl cannot be named here.
func NewInfoDebugPrettyPrinter(info TypeInfo) *InfoDebugPrettyPrinter {
	p := &InfoDebugPrettyPrinter{info: info}
	p.DefaultPrettyPrinterBase = ast.NewDefaultPrettyPrinterBase(p)
	return p
}

// NewScopedInfoDebugPrettyPrinter binds the same source printer to the
// real regular-entity producer of its single report operation. No scope
// is created here, and the ordinary constructor remains unchanged.
func NewScopedInfoDebugPrettyPrinter(info TypeInfo, regular func(ast.PIdnNode) st.Regular) *InfoDebugPrettyPrinter {
	if info == nil || regular == nil { panic("scoped debug printer requires its owner and regular query") }
	p := NewInfoDebugPrettyPrinter(info)
	p.scopedRegular = regular
	return p
}

// Info mirrors `val info`.
func (p *InfoDebugPrettyPrinter) Info() TypeInfo { return p.info }

// ShowId mirrors `override def showId(id) = super.showId(id) <+> parens("::" <+> showEntity(id))`.
func (p *InfoDebugPrettyPrinter) ShowId(id ast.PIdnNode) sourcebase.Doc {
	return p.DefaultPrettyPrinterBase.ShowId(id).Append(
		sourcebase.Parens(sourcebase.Text("::").Append(p.ShowEntity(id))))
}

// ShowEntity mirrors `def showEntity(id: PIdnNode): Doc`.
func (p *InfoDebugPrettyPrinter) ShowEntity(id ast.PIdnNode) sourcebase.Doc {
	value, ok := p.tryRegular(id)
	if !ok {
		return sourcebase.Text("non-regular entity")
	}
	switch r := any(value).(type) {
	case st.Regular:
		return sourcebase.Text(simpleClassName(r))
	default:
		return sourcebase.Text(fmt.Sprint(r))
	}
}

// tryRegular mirrors `Try(info.regular(id))`: ok is false for Failure.
// The ordinary, unscoped printer keeps its existing recovery behavior.
func (p *InfoDebugPrettyPrinter) tryRegular(id ast.PIdnNode) (value st.Regular, ok bool) {
	if p.scopedRegular != nil { return p.tryScopedRegular(id) }
	defer func() {
		if r := recover(); r != nil {
			value, ok = nil, false
		}
	}()
	return p.info.Regular(id), true
}

// Only the verified source-equivalent nonfatal lookup failures may be
// caught by the dormant scoped printer's Try. All other native failures
// must reach the request operation, which records interruption/evidence.
func (p *InfoDebugPrettyPrinter) tryScopedRegular(id ast.PIdnNode) (value st.Regular, ok bool) {
	completed := false
	defer func() {
		if completed { return }
		r := recover()
		switch e := r.(type) {
		case *util.LogicException:
			// TypeInfoImpl.regular's exact violation for a non-Regular entity;
			// other LogicException messages may be native owner invariants.
			if e != nil && e.Error() == "Logic error: found non-regular entity" { return }
		case sourcebase.ScopedAttributeCycleError:
			// Kiama Attribute.reportCycle / cached parameter reportCycle
			// throw IllegalStateException, which Scala Try catches.
			return
		}
		// No generic error/string/runtime/type-assertion/technical catch.
		panic(r)
	}()
	value = p.scopedRegular(id)
	ok = true
	completed = true
	return
}

// simpleClassName mirrors `r.getClass.getSimpleName`. The SymbolTable structs keep the names
// of their Scala case classes; entities are pointers, so the pointer is stripped.
func simpleClassName(r st.Regular) string {
	t := reflect.TypeOf(r)
	if t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	return t.Name()
}
