// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/cliTool/DependencyAnalysisCliCommand.scala

package silicon

import (
	"bufio"
	"fmt"
	"os"
	"strings"
	"time"

	"gobra-direct/viper/rt"
)

// DependencyAnalysisCliInput is the case class `DependencyAnalysisCliInput(args: Seq[String], exportTarget: Option[String])`.
//
// A parsed command line.
//
// @param args the arguments following the command name
// @param exportTarget the text following '>', if any
type DependencyAnalysisCliInput struct {
	args         []string
	exportTarget rt.Option[string]
}

// NewDependencyAnalysisCliInput is the constructor of DependencyAnalysisCliInput.
func NewDependencyAnalysisCliInput(args []string, exportTarget rt.Option[string]) *DependencyAnalysisCliInput {
	return &DependencyAnalysisCliInput{args: args, exportTarget: exportTarget}
}

// Args is the param val `args`.
func (x *DependencyAnalysisCliInput) Args() []string { return x.args }

// ExportTarget is the param val `exportTarget`.
func (x *DependencyAnalysisCliInput) ExportTarget() rt.Option[string] { return x.exportTarget }

func (*DependencyAnalysisCliInput) ProductPrefix() string { return "DependencyAnalysisCliInput" }
func (x *DependencyAnalysisCliInput) ProductElements() []any {
	return []any{x.args, x.exportTarget}
}

// DependencyAnalysisCliResult is the case class `DependencyAnalysisCliResult(lines: String*)`.
//
// The output of a command, which is written out by a [[DependencyAnalysisCliConsole]].
type DependencyAnalysisCliResult struct {
	lines []string
}

// NewDependencyAnalysisCliResult is the constructor of DependencyAnalysisCliResult.
func NewDependencyAnalysisCliResult(lines []string) *DependencyAnalysisCliResult {
	return &DependencyAnalysisCliResult{lines: lines}
}

// Lines is the param val `lines`.
func (x *DependencyAnalysisCliResult) Lines() []string { return x.lines }

func (*DependencyAnalysisCliResult) ProductPrefix() string { return "DependencyAnalysisCliResult" }
func (x *DependencyAnalysisCliResult) ProductElements() []any {
	return []any{x.lines}
}

// DependencyAnalysisCliResultObjT holds the members of the companion object DependencyAnalysisCliResult.
type DependencyAnalysisCliResultObjT struct{ _ byte }

// DependencyAnalysisCliResultObj is the singleton of the object DependencyAnalysisCliResult.
var DependencyAnalysisCliResultObj = &DependencyAnalysisCliResultObjT{}

// Empty is `val empty: DependencyAnalysisCliResult = DependencyAnalysisCliResult()`.
func (*DependencyAnalysisCliResultObjT) Empty() *DependencyAnalysisCliResult {
	return NewDependencyAnalysisCliResult(nil)
}

// DependencyAnalysisCliConsole is the trait `DependencyAnalysisCliConsole`.
//
// The connection of the CLI tool to its user. Commands normally just return a [[DependencyAnalysisCliResult]].
// Only commands that prompt for input or report progress while running need access to the console directly.
type DependencyAnalysisCliConsole interface {
	Is_DependencyAnalysisCliConsole()
	ReadLine() string
	PrintLine(line string)
	// Print is `final def print(result: DependencyAnalysisCliResult): Unit = result.lines foreach printLine`.
	Print(result *DependencyAnalysisCliResult)
}

// DependencyAnalysisCliConsole_Print is the final concrete member `print` of the trait DependencyAnalysisCliConsole.
func DependencyAnalysisCliConsole_Print(self DependencyAnalysisCliConsole, result *DependencyAnalysisCliResult) {
	for _, line := range result.Lines() {
		self.PrintLine(line)
	}
}

// StdDependencyAnalysisCliConsoleT is the object StdDependencyAnalysisCliConsole.
type StdDependencyAnalysisCliConsoleT struct {
	// reader is the shared buffered reader over stdin.
	reader *bufio.Reader
}

// StdDependencyAnalysisCliConsole is the singleton of the object StdDependencyAnalysisCliConsole.
var StdDependencyAnalysisCliConsole = &StdDependencyAnalysisCliConsoleT{reader: bufio.NewReader(os.Stdin)}

func (*StdDependencyAnalysisCliConsoleT) Is_DependencyAnalysisCliConsole() {}

// ReadLine is `override def readLine(): String = scala.io.StdIn.readLine()`.
func (x *StdDependencyAnalysisCliConsoleT) ReadLine() string {
	s, err := x.reader.ReadString('\n')
	if err != nil && s == "" {
		// readLine returns null at the end of the input, on which runInteractiveMode, the only caller, immediately invokes
		// a method. A Go string cannot be null, so that exception is raised here.
		panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.lang.NullPointerException",
			"Cannot invoke \"String.equalsIgnoreCase(String)\" because \"userInput\" is null")})
	}
	return strings.TrimSuffix(strings.TrimSuffix(s, "\n"), "\r")
}

// PrintLine is `override def printLine(line: String): Unit = println(line)`.
func (*StdDependencyAnalysisCliConsoleT) PrintLine(line string) { fmt.Println(line) }

// Print is the final member inherited from the trait.
func (x *StdDependencyAnalysisCliConsoleT) Print(result *DependencyAnalysisCliResult) {
	DependencyAnalysisCliConsole_Print(x, result)
}

// DependencyAnalysisCliCommand is the trait `DependencyAnalysisCliCommand`.
type DependencyAnalysisCliCommand interface {
	Is_DependencyAnalysisCliCommand()
	CmdName() string
	Aliases() []string
	ListedInHelp() bool
	Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult
	Description() string
	// Accept is `def accept(inputs: Seq[String]): Boolean = inputs.nonEmpty && (cmdName :: aliases).exists(inputs.head.equalsIgnoreCase)`.
	Accept(inputs []string) bool
}

// DependencyAnalysisCliCommand_Accept is the concrete member `accept` of the trait DependencyAnalysisCliCommand.
func DependencyAnalysisCliCommand_Accept(self DependencyAnalysisCliCommand, inputs []string) bool {
	if len(inputs) == 0 {
		return false
	}
	names := append([]string{self.CmdName()}, self.Aliases()...)
	for _, name := range names {
		if strings.EqualFold(inputs[0], name) {
			return true
		}
	}
	return false
}

// DependencyAnalysisCliCommandObjT holds the members of the companion object DependencyAnalysisCliCommand.
type DependencyAnalysisCliCommandObjT struct{ _ byte }

// DependencyAnalysisCliCommandObj is the singleton of the object DependencyAnalysisCliCommand.
var DependencyAnalysisCliCommandObj = &DependencyAnalysisCliCommandObjT{}

// dependencyAnalysisCliCommand is the anonymous class created by
// `DependencyAnalysisCliCommand.apply(name, descr, alternativeNames, isListedInHelp)(command)`.
type dependencyAnalysisCliCommand struct {
	cmdName      string
	aliases      []string
	listedInHelp bool
	cmd          func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult
	description  string
}

func (*dependencyAnalysisCliCommand) Is_DependencyAnalysisCliCommand() {}
func (c *dependencyAnalysisCliCommand) CmdName() string                { return c.cmdName }
func (c *dependencyAnalysisCliCommand) Aliases() []string              { return c.aliases }
func (c *dependencyAnalysisCliCommand) ListedInHelp() bool             { return c.listedInHelp }
func (c *dependencyAnalysisCliCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return c.cmd
}
func (c *dependencyAnalysisCliCommand) Description() string { return c.description }
func (c *dependencyAnalysisCliCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// Apply is `def apply(name: String, descr: String, alternativeNames: List[String] = List.empty, isListedInHelp: Boolean = true)(command: DependencyAnalysisCliInput => DependencyAnalysisCliResult): DependencyAnalysisCliCommand`.
// Scala default arguments are passed explicitly by callers.
func (*DependencyAnalysisCliCommandObjT) Apply(name string, descr string, alternativeNames []string, isListedInHelp bool,
	command func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult) DependencyAnalysisCliCommand {
	return &dependencyAnalysisCliCommand{
		cmdName:      name,
		aliases:      alternativeNames,
		listedInHelp: isListedInHelp,
		cmd:          command,
		description:  descr,
	}
}

// DependencyAnalysisCliToolExtension is the trait `DependencyAnalysisCliToolExtension`.
//
// A named group of commands that is listed separately in the command overview.
type DependencyAnalysisCliToolExtension interface {
	Is_DependencyAnalysisCliToolExtension()
	Name() string
	Commands() []DependencyAnalysisCliCommand
	// GetInfoString is `def getInfoString(separator: String): String = s"$name$separator\t${commands.map(_.description).mkString(s"$separator\t")}"`.
	GetInfoString(separator string) string
}

// DependencyAnalysisCliToolExtension_GetInfoString is the concrete member `getInfoString` of the trait DependencyAnalysisCliToolExtension.
func DependencyAnalysisCliToolExtension_GetInfoString(self DependencyAnalysisCliToolExtension, separator string) string {
	parts := rt.Map1(self.Commands(), func(c DependencyAnalysisCliCommand) string { return c.Description() })
	return self.Name() + separator + "\t" + strings.Join(parts, separator+"\t")
}

// DependencyAnalysisCliSupportT holds the members of the object DependencyAnalysisCliSupport.
type DependencyAnalysisCliSupportT struct{ _ byte }

// DependencyAnalysisCliSupport is the singleton of the object DependencyAnalysisCliSupport.
var DependencyAnalysisCliSupport = &DependencyAnalysisCliSupportT{}

// GetSourceInfoString is `def getSourceInfoString(nodes: Set[DependencyAnalysisNode]): String`.
func (*DependencyAnalysisCliSupportT) GetSourceInfoString(nodes rt.Set[DependencyAnalysisNode]) string {
	return UserLevelDependencyAnalysisNodeObj.MkUserLevelString(nodes, "\n\t")
}

// GetQueriedNodesFromInput is `def getQueriedNodesFromInput(queries: FinalGraphInterpreter, inputs: Set[String]): Set[DependencyAnalysisNode]`.
func (*DependencyAnalysisCliSupportT) GetQueriedNodesFromInput(queries *FinalGraphInterpreter, inputs rt.Set[string]) rt.Set[DependencyAnalysisNode] {
	var out []DependencyAnalysisNode
	for _, input := range inputs.ToSeq() {
		parts := rt.JavaSplit(input, "@")
		if len(parts) == 2 {
			if i, ok := parseStringToIntOption(parts[1]); ok {
				out = append(out, queries.GetNodesByPosition(parts[0], i).ToSeq()...)
			}
		} else if len(parts) == 1 {
			if i, ok := parseStringToIntOption(parts[0]); ok {
				out = append(out, queries.GetNodesByLine(i).ToSeq()...)
			}
		}
	}
	return rt.SetOf(out...)
}

// MeasureTime is `def measureTime[T](function: => T): (T, Double)`.
// The generic member is written as a package-level function because Go methods cannot have type parameters.
func DependencyAnalysisCliSupport_MeasureTime[T any](function func() T) rt.Tuple2[T, float64] {
	startAnalysis := time.Now()
	res := function()
	endAnalysis := time.Now()
	durationMs := float64(endAnalysis.Sub(startAnalysis).Nanoseconds()) / 1e6
	return rt.T2(res, durationMs)
}
