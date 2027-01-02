// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/cliTool/DebugDependencyAnalysisCliExtension.scala

package silicon

import (
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DebugDependencyAnalysisCliExtension is the class `DebugDependencyAnalysisCliExtension(queries: FinalGraphInterpreter, options: DependencyAnalysisOptions)`
// extending DependencyAnalysisCliToolExtension.
type DebugDependencyAnalysisCliExtension struct {
	queries *FinalGraphInterpreter
	options *DependencyAnalysisOptions

	commands []DependencyAnalysisCliCommand
}

// NewDebugDependencyAnalysisCliExtension is the constructor of DebugDependencyAnalysisCliExtension.
func NewDebugDependencyAnalysisCliExtension(queries *FinalGraphInterpreter, options *DependencyAnalysisOptions) *DebugDependencyAnalysisCliExtension {
	x := &DebugDependencyAnalysisCliExtension{queries: queries, options: options}
	x.commands = []DependencyAnalysisCliCommand{
		NewAssumptionTypesCommand(x.queries),
		NewAssertionTypesCommand(x.queries),
		NewLowLevelNodesCommand(x.queries),
		NewWeirdNodesCommand(x.queries, x.options),
	}
	return x
}

func (*DebugDependencyAnalysisCliExtension) Is_DependencyAnalysisCliToolExtension() {}

// Name is `override val name: String = "Debug Features"`.
func (*DebugDependencyAnalysisCliExtension) Name() string { return "Debug Features" }

// Commands is the `override val commands: List[DependencyAnalysisCliCommand]`.
func (x *DebugDependencyAnalysisCliExtension) Commands() []DependencyAnalysisCliCommand {
	return x.commands
}

// GetInfoString is the concrete member `getInfoString` of the trait DependencyAnalysisCliToolExtension.
func (x *DebugDependencyAnalysisCliExtension) GetInfoString(separator string) string {
	return DependencyAnalysisCliToolExtension_GetInfoString(x, separator)
}

// debugCliTypesPerNodeString is `typesPerNode.mkString("\n")` of a Map.
func debugCliTypesPerNodeString(typesPerNode rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[silver.OriginType]]) string {
	return strings.Join(rt.Map1(typesPerNode.Entries(), func(e rt.Tuple2[silver.DependencyAnalysisSourceInfo, rt.Set[silver.OriginType]]) string {
		return rt.Str(e.F1) + " -> " + rt.Str(e.F2)
	}), "\n")
}

// AssumptionTypesCommand is the nested class `DebugDependencyAnalysisCliExtension.AssumptionTypesCommand`.
type AssumptionTypesCommand struct {
	queries *FinalGraphInterpreter
}

// NewAssumptionTypesCommand is the constructor of AssumptionTypesCommand.
// In Scala this class is nested in DebugDependencyAnalysisCliExtension and captures its enclosing instance's queries.
func NewAssumptionTypesCommand(queries *FinalGraphInterpreter) *AssumptionTypesCommand {
	return &AssumptionTypesCommand{queries: queries}
}

func (*AssumptionTypesCommand) Is_DependencyAnalysisCliCommand() {}

// CmdName is `override val cmdName: String = "assumptionTypes"`.
func (*AssumptionTypesCommand) CmdName() string { return "assumptionTypes" }

// Aliases is the default `val aliases: List[String] = List.empty`.
func (*AssumptionTypesCommand) Aliases() []string { return nil }

// ListedInHelp is the default `val listedInHelp: Boolean = true`.
func (*AssumptionTypesCommand) ListedInHelp() bool { return true }

// Cmd is the `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *AssumptionTypesCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		if len(input.Args()) == 0 {
			return NewDependencyAnalysisCliResult([]string{debugCliTypesPerNodeString(c.getAssumptionTypesPerNode())})
		}
		var lines []string
		for _, a := range input.Args() {
			if i, ok := parseStringToIntOption(a); ok {
				lines = append(lines, rt.Str(i)+": "+rt.Str(c.getAssumptionTypesByLine(i)))
			}
		}
		return NewDependencyAnalysisCliResult(lines)
	}
}

// Description is the `override val description: String`.
func (*AssumptionTypesCommand) Description() string {
	return "'assumptionTypes [line numbers]' to print the assumption types of all nodes or just the provided lines"
}

// Accept is the default trait member.
func (c *AssumptionTypesCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// getAssumptionTypesByLine is `private def getAssumptionTypesByLine(line: Int): Set[OriginType]`.
func (c *AssumptionTypesCommand) getAssumptionTypesByLine(line int) rt.Set[silver.OriginType] {
	var out []silver.OriginType
	for _, n := range c.queries.GetNodesByLine(line).ToSeq() {
		if a, ok := n.(GeneralAssumptionNode); ok {
			out = append(out, a.OriginType())
		}
	}
	return rt.SetOf(out...)
}

// getAssumptionTypesPerNode is `private def getAssumptionTypesPerNode: Map[DependencyAnalysisSourceInfo, Set[OriginType]]`.
func (c *AssumptionTypesCommand) getAssumptionTypesPerNode() rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[silver.OriginType]] {
	return c.getAssumptionTypesPerNode2(c.queries.GetAssumptionNodes())
}

// getAssumptionTypesPerNode2 is `private def getAssumptionTypesPerNode(nodes: Set[GeneralAssumptionNode]): Map[DependencyAnalysisSourceInfo, Set[OriginType]]`.
func (c *AssumptionTypesCommand) getAssumptionTypesPerNode2(nodes rt.Set[GeneralAssumptionNode]) rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[silver.OriginType]] {
	return rt.GroupBy(nodes.ToSeq(), func(n GeneralAssumptionNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	}).MapValues(func(ns []GeneralAssumptionNode) rt.Set[silver.OriginType] {
		return rt.SetOf(rt.Map1(ns, func(n GeneralAssumptionNode) silver.OriginType { return n.OriginType() })...)
	})
}

// AssertionTypesCommand is the nested class `DebugDependencyAnalysisCliExtension.AssertionTypesCommand`.
type AssertionTypesCommand struct {
	queries *FinalGraphInterpreter
}

// NewAssertionTypesCommand is the constructor of AssertionTypesCommand.
func NewAssertionTypesCommand(queries *FinalGraphInterpreter) *AssertionTypesCommand {
	return &AssertionTypesCommand{queries: queries}
}

func (*AssertionTypesCommand) Is_DependencyAnalysisCliCommand() {}

// CmdName is `override val cmdName: String = "assertionTypes"`.
func (*AssertionTypesCommand) CmdName() string { return "assertionTypes" }

// Aliases is the default `val aliases: List[String] = List.empty`.
func (*AssertionTypesCommand) Aliases() []string { return nil }

// ListedInHelp is the default `val listedInHelp: Boolean = true`.
func (*AssertionTypesCommand) ListedInHelp() bool { return true }

// Cmd is the `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *AssertionTypesCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		if len(input.Args()) == 0 {
			return NewDependencyAnalysisCliResult([]string{debugCliTypesPerNodeString(c.getAssertionTypesPerNode())})
		}
		var lines []string
		for _, a := range input.Args() {
			if i, ok := parseStringToIntOption(a); ok {
				lines = append(lines, rt.Str(i)+": "+rt.Str(c.getAssertionTypesByLine(i)))
			}
		}
		return NewDependencyAnalysisCliResult(lines)
	}
}

// Description is the `override val description: String`.
func (*AssertionTypesCommand) Description() string {
	return "'assertionTypes [line numbers]' to print the assertion types of all nodes or just the provided lines"
}

// Accept is the default trait member.
func (c *AssertionTypesCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// getAssertionTypesByLine is `private def getAssertionTypesByLine(line: Int): Set[OriginType]`.
func (c *AssertionTypesCommand) getAssertionTypesByLine(line int) rt.Set[silver.OriginType] {
	var out []silver.OriginType
	for _, n := range c.queries.GetNodesByLine(line).ToSeq() {
		if a, ok := n.(GeneralAssertionNode); ok {
			out = append(out, a.OriginType())
		}
	}
	return rt.SetOf(out...)
}

// getAssertionTypesPerNode is `private def getAssertionTypesPerNode: Map[DependencyAnalysisSourceInfo, Set[OriginType]]`.
func (c *AssertionTypesCommand) getAssertionTypesPerNode() rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[silver.OriginType]] {
	return c.getAssertionTypesPerNode2(c.queries.GetAssertionNodes())
}

// getAssertionTypesPerNode2 is `private def getAssertionTypesPerNode(nodes: Set[GeneralAssertionNode]): Map[DependencyAnalysisSourceInfo, Set[OriginType]]`.
func (c *AssertionTypesCommand) getAssertionTypesPerNode2(nodes rt.Set[GeneralAssertionNode]) rt.Map[silver.DependencyAnalysisSourceInfo, rt.Set[silver.OriginType]] {
	return rt.GroupBy(nodes.ToSeq(), func(n GeneralAssertionNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	}).MapValues(func(ns []GeneralAssertionNode) rt.Set[silver.OriginType] {
		return rt.SetOf(rt.Map1(ns, func(n GeneralAssertionNode) silver.OriginType { return n.OriginType() })...)
	})
}

// LowLevelNodesCommand is the nested class `DebugDependencyAnalysisCliExtension.LowLevelNodesCommand`.
type LowLevelNodesCommand struct {
	queries *FinalGraphInterpreter
}

// NewLowLevelNodesCommand is the constructor of LowLevelNodesCommand.
func NewLowLevelNodesCommand(queries *FinalGraphInterpreter) *LowLevelNodesCommand {
	return &LowLevelNodesCommand{queries: queries}
}

func (*LowLevelNodesCommand) Is_DependencyAnalysisCliCommand() {}

// CmdName is `override val cmdName: String = "lowLevelNodes"`.
func (*LowLevelNodesCommand) CmdName() string { return "lowLevelNodes" }

// Aliases is the default `val aliases: List[String] = List.empty`.
func (*LowLevelNodesCommand) Aliases() []string { return nil }

// ListedInHelp is the default `val listedInHelp: Boolean = true`.
func (*LowLevelNodesCommand) ListedInHelp() bool { return true }

// Cmd is the `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *LowLevelNodesCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(input *DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		var lines []string
		for _, a := range input.Args() {
			if i, ok := parseStringToIntOption(a); ok {
				nodes := c.getLowLevelNodesByLine(i)
				parts := rt.Map1(nodes, func(n DependencyAnalysisNode) string { return rt.Str(n) })
				lines = append(lines, rt.Str(i)+":\n\t"+strings.Join(parts, "\n\t"))
			}
		}
		return NewDependencyAnalysisCliResult(lines)
	}
}

// Description is the `override val description: String`.
func (*LowLevelNodesCommand) Description() string {
	return "'lowLevelNodes [line numbers]' to print all low-level nodes of the provided lines"
}

// Accept is `override def accept(inputs: Seq[String]): Boolean = super.accept(inputs) && inputs.tail.nonEmpty`.
func (c *LowLevelNodesCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs) && len(inputs) > 1
}

// getLowLevelNodesByLine is `private def getLowLevelNodesByLine(line: Int): List[DependencyAnalysisNode]`.
func (c *LowLevelNodesCommand) getLowLevelNodesByLine(line int) []DependencyAnalysisNode {
	return rt.SortBy(c.queries.GetNodesByLine(line).ToSeq(), func(n DependencyAnalysisNode) int { return n.Id() })
}

// WeirdNodesCommand is the nested class `DebugDependencyAnalysisCliExtension.WeirdNodesCommand`.
type WeirdNodesCommand struct {
	queries *FinalGraphInterpreter
	options *DependencyAnalysisOptions
}

// NewWeirdNodesCommand is the constructor of WeirdNodesCommand.
func NewWeirdNodesCommand(queries *FinalGraphInterpreter, options *DependencyAnalysisOptions) *WeirdNodesCommand {
	return &WeirdNodesCommand{queries: queries, options: options}
}

func (*WeirdNodesCommand) Is_DependencyAnalysisCliCommand() {}

// CmdName is `override val cmdName: String = "weirdNodes"`.
func (*WeirdNodesCommand) CmdName() string { return "weirdNodes" }

// Aliases is the default `val aliases: List[String] = List.empty`.
func (*WeirdNodesCommand) Aliases() []string { return nil }

// ListedInHelp is the default `val listedInHelp: Boolean = true`.
func (*WeirdNodesCommand) ListedInHelp() bool { return true }

// Cmd is the `override val cmd: DependencyAnalysisCliInput => DependencyAnalysisCliResult`.
func (c *WeirdNodesCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		return NewDependencyAnalysisCliResult(append([]string(nil), c.getWeirdNodeStrings()...))
	}
}

// Description is the `override val description: String`.
func (*WeirdNodesCommand) Description() string {
	return "'weirdNodes' to print weird nodes"
}

// Accept is the default trait member.
func (c *WeirdNodesCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// weirdNodePattern is the `private val weirdNodePattern`.
var weirdNodesCommandWeirdNodePattern = regexp.MustCompile(`\b(function|func|method|requires|ensures|preserves|pure|axiom|if|else|while|for|interface|domain|adt|struct|package|import|type)\b`)

// getWeirdNodeStrings is `private def getWeirdNodeStrings: Seq[String]`.
func (c *WeirdNodesCommand) getWeirdNodeStrings() []string {
	var nodes []DependencyAnalysisNode
	for _, n := range c.queries.GetNodes().ToSeq() {
		if _, ok := n.OriginType().(silver.InternalType); !ok {
			nodes = append(nodes, n)
		}
	}
	grouped := rt.GroupBy(nodes, func(n DependencyAnalysisNode) silver.DependencyAnalysisSourceInfo {
		return n.SourceInfo()
	})
	var out []string
	for _, e := range grouped.Entries() {
		if weirdNodesCommandWeirdNodePattern.FindStringIndex(rt.Str(e.F1)) != nil {
			out = append(out, c.getSingleNodeString(e))
		}
	}
	return out
}

// getSingleNodeString is `private def getSingleNodeString(infoAndNodes: (DependencyAnalysisSourceInfo, Set[DependencyAnalysisNode])): String`.
func (c *WeirdNodesCommand) getSingleNodeString(infoAndNodes rt.Tuple2[silver.DependencyAnalysisSourceInfo, []DependencyAnalysisNode]) string {
	sourceInfo, nodes := infoAndNodes.F1, infoAndNodes.F2
	lowLevelNodesStr := ""
	if c.options.EnableDebugging() {
		parts := rt.Map1(nodes, func(n DependencyAnalysisNode) string {
			return n.GetNodeString() + " | " + rt.Str(n.OriginType())
		})
		// nodes is a Set in Scala, and mapping it yields a Set: equal strings are listed only once.
		lowLevelNodesStr = "\n\t" + strings.Join(rt.SetOf(parts...).ToSeq(), "\n\t")
	}
	return "\n--\n" + sourceInfo.String() + lowLevelNodesStr + "\n--"
}
