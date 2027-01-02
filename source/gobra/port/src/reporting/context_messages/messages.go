// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/Message.scala
// at Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06, blob 81c00947ca927e7df6a5a9f6bf2e55eb99b09c4b.

// Package context_messages holds the type-checking messages of Message.scala (whose payloads are the
// parser AST and, for TypeCheckSuccessMessage, frontend/info) and DesugaredMessage and
// AppliedInternalTransformsMessage (ast/internal). ParsedInputMessage is in package frontend, all
// other messages are in package reporting.
//
// This package is above reporting, ast/internal and frontend/info, so none of those, nor anything
// they import, may import it. frontend/info/context, frontend/desugar and the root package may.
// See reporting/message.go for the translation notes shared by all messages.
package context_messages

import (
	"fmt"
	"slices"

	"gobra-direct/ast/frontend"
	in "gobra-direct/ast/ast_internal"
	"gobra-direct/frontend/info"
	"gobra-direct/reporting"
)

type TypeCheckSuccessMessage struct {
	Inputs           []string
	TaskName         string
	TypeInfo         func() info.TypeInfo
	Ast              func() *frontend.PPackage
	ErasedGhostCode  func() string
	GoifiedGhostCode func() string
}

func NewTypeCheckSuccessMessage(inputs []string, taskName string, typeInfo func() info.TypeInfo, ast func() *frontend.PPackage, erasedGhostCode, goifiedGhostCode func() string) TypeCheckSuccessMessage {
	return TypeCheckSuccessMessage{Inputs: slices.Clone(inputs), TaskName: taskName, TypeInfo: typeInfo, Ast: ast, ErasedGhostCode: erasedGhostCode, GoifiedGhostCode: goifiedGhostCode}
}

func (TypeCheckSuccessMessage) Name() string                        { return "type_check_success_message" }
func (m TypeCheckSuccessMessage) GetInputs() []string               { return slices.Clone(m.Inputs) }
func (m TypeCheckSuccessMessage) GetAstFormatted() func() string {
	return func() string { return m.Ast().Formatted() }
}
func (m TypeCheckSuccessMessage) GetErasedGhostCode() func() string { return m.ErasedGhostCode }
func (m TypeCheckSuccessMessage) GetGoifiedGhostCode() func() string { return m.GoifiedGhostCode }
func (m TypeCheckSuccessMessage) StatsTaskName() string { return m.TaskName }
func (m TypeCheckSuccessMessage) StatsTypeInfo() reporting.StatsTypeInfo {
	return statsTypeInfo{m.TypeInfo()}
}

// The collector needs the internal TypeInfo of each transitive external handle.
// Project those at the boundary, where both packages can be imported.
type statsTypeInfo struct{ info.TypeInfo }

func (t statsTypeInfo) StatsTransitiveTypeInfos() []reporting.StatsTypeInfo {
	transitive := t.GetTransitiveTypeInfos()
	out := make([]reporting.StatsTypeInfo, 0, len(transitive))
	for imported := range transitive {
		out = append(out, statsTypeInfo{imported.GetTypeInfo()})
	}
	return out
}

func (m TypeCheckSuccessMessage) String() string {
	return fmt.Sprintf("type_check_success_message(taskName=%s, files=%s)", m.TaskName, reporting.VectorString(m.Inputs))
}

type TypeCheckFailureMessage struct {
	Inputs      []string
	PackageName frontend.PPkg
	Ast         func() *frontend.PPackage
	Result      []reporting.VerifierError
}

func NewTypeCheckFailureMessage(inputs []string, packageName frontend.PPkg, ast func() *frontend.PPackage, result []reporting.VerifierError) TypeCheckFailureMessage {
	return TypeCheckFailureMessage{Inputs: slices.Clone(inputs), PackageName: packageName, Ast: ast, Result: slices.Clone(result)}
}

func (TypeCheckFailureMessage) Name() string          { return "type_check_failure_message" }
func (m TypeCheckFailureMessage) GetInputs() []string { return slices.Clone(m.Inputs) }
func (m TypeCheckFailureMessage) GetAstFormatted() func() string {
	return func() string { return m.Ast().Formatted() }
}
func (m TypeCheckFailureMessage) GetResult() []reporting.VerifierError { return slices.Clone(m.Result) }
func (m TypeCheckFailureMessage) String() string {
	return fmt.Sprintf("type_check_failure_message(files=%s, package=%s, failures=%s)",
		reporting.VectorString(m.Inputs), m.PackageName, reporting.CommaSeparated(m.Result))
}

type TypeCheckDebugMessage struct {
	Inputs        []string
	Ast           func() *frontend.PPackage
	DebugTypeInfo func() string
}

func NewTypeCheckDebugMessage(inputs []string, ast func() *frontend.PPackage, debugTypeInfo func() string) TypeCheckDebugMessage {
	return TypeCheckDebugMessage{Inputs: slices.Clone(inputs), Ast: ast, DebugTypeInfo: debugTypeInfo}
}

func (TypeCheckDebugMessage) Name() string          { return "type_check_debug_message" }
func (m TypeCheckDebugMessage) GetInputs() []string { return slices.Clone(m.Inputs) }
func (m TypeCheckDebugMessage) GetAstFormatted() func() string {
	return func() string { return m.Ast().Formatted() }
}
func (m TypeCheckDebugMessage) GetDebugTypeInfo() func() string { return m.DebugTypeInfo }
func (m TypeCheckDebugMessage) String() string {
	return fmt.Sprintf("type_check_debug_message(files=%s)", reporting.VectorString(m.Inputs))
}

type DesugaredMessage struct {
	Inputs   []string
	Internal func() *in.Program
}

func NewDesugaredMessage(inputs []string, internal func() *in.Program) DesugaredMessage {
	return DesugaredMessage{Inputs: slices.Clone(inputs), Internal: internal}
}

func (DesugaredMessage) Name() string { return "desugared_message" }
func (m DesugaredMessage) GetInputs() []string { return slices.Clone(m.Inputs) }
func (m DesugaredMessage) GetInternalFormatted() func() string {
	return func() string { return m.Internal().String() }
}
func (m DesugaredMessage) String() string {
	return fmt.Sprintf("desugared_message(files=%s)", reporting.VectorString(m.Inputs))
}

type AppliedInternalTransformsMessage struct {
	Inputs   []string
	Internal func() *in.Program
}

func NewAppliedInternalTransformsMessage(inputs []string, internal func() *in.Program) AppliedInternalTransformsMessage {
	return AppliedInternalTransformsMessage{Inputs: slices.Clone(inputs), Internal: internal}
}

func (AppliedInternalTransformsMessage) Name() string { return "transform_message" }
func (m AppliedInternalTransformsMessage) GetInputs() []string { return slices.Clone(m.Inputs) }
func (m AppliedInternalTransformsMessage) GetInternalFormatted() func() string {
	return func() string { return m.Internal().String() }
}
func (m AppliedInternalTransformsMessage) String() string {
	return fmt.Sprintf("transform_message(files=%s)", reporting.VectorString(m.Inputs))
}

// reporting.FileWriterReporter matches these messages through the Report interfaces. Without
// these assertions, a changed method would make it ignore a message silently.
var (
	_ reporting.StatsTypeCheckSuccessReport = TypeCheckSuccessMessage{}
	_ reporting.TypeCheckFailureReport = TypeCheckFailureMessage{}
	_ reporting.TypeCheckDebugReport   = TypeCheckDebugMessage{}
	_ reporting.InternalProgramReport  = DesugaredMessage{}
	_ reporting.InternalProgramReport  = AppliedInternalTransformsMessage{}
)
