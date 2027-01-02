// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/cliTool/TestDependencyAnalysisCliExtension.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// [[DependencyGraphTestSupporter]] fails with an assertion at the end of a test run, so these commands write to the
// console while they run instead of returning a result, which would lose the findings reported before the failure.
//
// TestDependencyAnalysisCliExtension is the class `TestDependencyAnalysisCliExtension(queries: FinalGraphInterpreter, console: DependencyAnalysisCliConsole)`
// extending DependencyAnalysisCliToolExtension.
type TestDependencyAnalysisCliExtension struct {
	queries *FinalGraphInterpreter
	console DependencyAnalysisCliConsole

	commands []DependencyAnalysisCliCommand
}

// NewTestDependencyAnalysisCliExtension is the constructor of TestDependencyAnalysisCliExtension.
func NewTestDependencyAnalysisCliExtension(queries *FinalGraphInterpreter, console DependencyAnalysisCliConsole) *TestDependencyAnalysisCliExtension {
	x := &TestDependencyAnalysisCliExtension{queries: queries, console: console}
	x.commands = []DependencyAnalysisCliCommand{
		NewTestAllCommand(x),
		NewNodeTypeTestCommand(x),
		NewDependenciesTestCommand(x),
	}
	return x
}

func (*TestDependencyAnalysisCliExtension) Is_DependencyAnalysisCliToolExtension() {}

// Name is `override val name: String = "Test Features"`.
func (*TestDependencyAnalysisCliExtension) Name() string { return "Test Features" }

// Commands is the `override val commands: List[DependencyAnalysisCliCommand] = List(...)`.
func (x *TestDependencyAnalysisCliExtension) Commands() []DependencyAnalysisCliCommand {
	return x.commands
}

// GetInfoString is the concrete member `getInfoString` of the trait DependencyAnalysisCliToolExtension.
func (x *TestDependencyAnalysisCliExtension) GetInfoString(separator string) string {
	return DependencyAnalysisCliToolExtension_GetInfoString(x, separator)
}

// TestAllCommand is the nested class `TestDependencyAnalysisCliExtension.TestAllCommand`.
type TestAllCommand struct {
	ext *TestDependencyAnalysisCliExtension
}

// NewTestAllCommand is the constructor of TestAllCommand.
func NewTestAllCommand(ext *TestDependencyAnalysisCliExtension) *TestAllCommand {
	return &TestAllCommand{ext: ext}
}

func (*TestAllCommand) Is_DependencyAnalysisCliCommand() {}
func (*TestAllCommand) CmdName() string                  { return "test" }
func (*TestAllCommand) Aliases() []string                { return nil }
func (*TestAllCommand) ListedInHelp() bool               { return true }

// Description is `override val description: String = s"""'$cmdName' to test all node types and dependencies with respect to the @dependencyInfo(...) annotations"""`.
func (*TestAllCommand) Description() string {
	return "'test' to test all node types and dependencies with respect to the @dependencyInfo(...) annotations"
}

// Cmd is `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *TestAllCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		queries := c.ext.queries
		console := c.ext.console
		testSupporter := NewDependencyGraphTestSupporter(queries, console.PrintLine)
		if queries.GetAssertionNodesWithFailures().NonEmpty() {
			console.PrintLine(fmt.Sprintf("Program contains verification failures at \n\t%s",
				rt.MkString(queries.GetAssertionNodesWithFailures().ToSeq(), "", "\n\t", "")))
		}
		testSupporter.TestDependencies()
		testSupporter.TestNodeTypes()
		return DependencyAnalysisCliResultObj.Empty()
	}
}

func (c *TestAllCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// NodeTypeTestCommand is the nested class `TestDependencyAnalysisCliExtension.NodeTypeTestCommand`.
type NodeTypeTestCommand struct {
	ext *TestDependencyAnalysisCliExtension
}

// NewNodeTypeTestCommand is the constructor of NodeTypeTestCommand.
func NewNodeTypeTestCommand(ext *TestDependencyAnalysisCliExtension) *NodeTypeTestCommand {
	return &NodeTypeTestCommand{ext: ext}
}

func (*NodeTypeTestCommand) Is_DependencyAnalysisCliCommand() {}
func (*NodeTypeTestCommand) CmdName() string                  { return "testNodeTypes" }
func (*NodeTypeTestCommand) Aliases() []string                { return nil }
func (*NodeTypeTestCommand) ListedInHelp() bool               { return true }

// Description is `override val description: String = s"""'$cmdName [line numbers]' to test the node type with respect to the @dependencyInfo(...) annotations"""`.
func (*NodeTypeTestCommand) Description() string {
	return "'testNodeTypes [line numbers]' to test the node type with respect to the @dependencyInfo(...) annotations"
}

// Cmd is `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *NodeTypeTestCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		queries := c.ext.queries
		console := c.ext.console
		testSupporter := NewDependencyGraphTestSupporter(queries, console.PrintLine)
		if len(input.Args()) == 0 {
			testSupporter.TestNodeTypes()
		} else {
			for _, a := range input.Args() {
				if line, ok := parseStringToIntOption(a); ok {
					testSupporter.TestNodeTypes2(queries.GetNodesByLine(line))
				}
			}
		}
		return DependencyAnalysisCliResultObj.Empty()
	}
}

func (c *NodeTypeTestCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// DependenciesTestCommand is the nested class `TestDependencyAnalysisCliExtension.DependenciesTestCommand`.
type DependenciesTestCommand struct {
	ext *TestDependencyAnalysisCliExtension
}

// NewDependenciesTestCommand is the constructor of DependenciesTestCommand.
func NewDependenciesTestCommand(ext *TestDependencyAnalysisCliExtension) *DependenciesTestCommand {
	return &DependenciesTestCommand{ext: ext}
}

func (*DependenciesTestCommand) Is_DependencyAnalysisCliCommand() {}
func (*DependenciesTestCommand) CmdName() string                  { return "testDependencies" }
func (*DependenciesTestCommand) Aliases() []string                { return nil }
func (*DependenciesTestCommand) ListedInHelp() bool               { return true }

// Description is `override val description: String = s"""'$cmdName [line numbers]' to test the node type with respect to the @dependencyInfo(...) annotations"""`.
func (*DependenciesTestCommand) Description() string {
	return "'testDependencies [line numbers]' to test the node type with respect to the @dependencyInfo(...) annotations"
}

// Cmd is `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *DependenciesTestCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		queries := c.ext.queries
		console := c.ext.console
		testSupporter := NewDependencyGraphTestSupporter(queries, console.PrintLine)
		if len(input.Args()) == 0 {
			testSupporter.TestDependencies()
		} else {
			for _, a := range input.Args() {
				if line, ok := parseStringToIntOption(a); ok {
					var testResult []rt.Option[bool]
					for _, n := range UserLevelDependencyAnalysisNodeObj.From(queries.GetNodesByLine(line).ToSeq()).ToSeq() {
						testResult = append(testResult, testSupporter.TestDependencies2(n))
					}
					allEmpty := true
					for _, t := range testResult {
						if t.IsDefined() {
							allEmpty = false
							break
						}
					}
					resultStr := ""
					if allEmpty {
						resultStr = "Skipped."
					} else {
						passed := true
						for _, t := range testResult {
							if t.IsDefined() {
								if b, ok := t.Unpack(); !ok || !b {
									passed = false
									break
								}
							}
						}
						if passed {
							resultStr = "Passed."
						} else {
							resultStr = "Failed."
						}
					}
					console.PrintLine(fmt.Sprintf("Line %s: %s", rt.Str(line), resultStr))
				}
			}
		}
		return DependencyAnalysisCliResultObj.Empty()
	}
}

func (c *DependenciesTestCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}
