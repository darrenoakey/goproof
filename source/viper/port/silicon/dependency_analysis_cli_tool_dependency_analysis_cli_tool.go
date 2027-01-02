// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/cliTool/DependencyAnalysisCliTool.scala

package silicon

import (
	"fmt"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// DependencyAnalysisCliToolObjT holds the members of the object DependencyAnalysisCliTool.
type DependencyAnalysisCliToolObjT struct{ _ byte }

// DependencyAnalysisCliToolObj is the singleton of the object DependencyAnalysisCliTool.
var DependencyAnalysisCliToolObj = &DependencyAnalysisCliToolObjT{}

// Apply is
// `def apply(queries: FinalGraphInterpreter, program: ast.Program, verificationErrors: List[Failure], options: DependencyAnalysisOptions, console: DependencyAnalysisCliConsole = StdDependencyAnalysisCliConsole): DependencyAnalysisCliTool`.
// Scala default arguments are passed explicitly by callers.
//
// @return a CLI tool offering all available commands for the given analysis result
func (*DependencyAnalysisCliToolObjT) Apply(queries *FinalGraphInterpreter, program *silver.Program, verificationErrors []*Failure,
	options *DependencyAnalysisOptions, console DependencyAnalysisCliConsole) *DependencyAnalysisCliTool {
	coreCommands := NewCoreDependencyAnalysisCliCommands(queries, program, verificationErrors).Commands()
	extensions := []DependencyAnalysisCliToolExtension{
		NewDebugDependencyAnalysisCliExtension(queries, options),
		NewTestDependencyAnalysisCliExtension(queries, console),
	}
	return NewDependencyAnalysisCliTool(coreCommands, extensions, func() bool {
		return len(verificationErrors) > 0 || queries.GetAssertionNodesWithFailures().NonEmpty()
	}, console)
}

// DependencyAnalysisCliTool is the class
//
//	DependencyAnalysisCliTool(coreCommands: List[DependencyAnalysisCliCommand], extensions: List[DependencyAnalysisCliToolExtension],
//	                          programHasFailures: => Boolean, console: DependencyAnalysisCliConsole)
//
// Parses command lines, runs the matching command, and writes out its result.
//
// @param coreCommands commands listed individually in the command overview
// @param extensions groups of further commands
// @param programHasFailures whether the analyzed program failed to verify; only evaluated in interactive mode
type DependencyAnalysisCliTool struct {
	coreCommands       []DependencyAnalysisCliCommand
	extensions         []DependencyAnalysisCliToolExtension
	programHasFailures func() bool
	console            DependencyAnalysisCliConsole

	// helpCommand is the private val `helpCommand: DependencyAnalysisCliCommand`.
	helpCommand DependencyAnalysisCliCommand
	// listedCommands is the private val `listedCommands: List[DependencyAnalysisCliCommand] = helpCommand :: coreCommands`.
	listedCommands []DependencyAnalysisCliCommand
	// allCommands is the private val `allCommands: List[DependencyAnalysisCliCommand] = listedCommands ++ extensions.flatMap(_.commands)`.
	allCommands []DependencyAnalysisCliCommand
}

// dependencyAnalysisCliHelpCommand is the anonymous class created by `new DependencyAnalysisCliCommand { ... }`
// for the private val helpCommand.
type dependencyAnalysisCliHelpCommand struct {
	tool *DependencyAnalysisCliTool
}

func (*dependencyAnalysisCliHelpCommand) Is_DependencyAnalysisCliCommand() {}
func (*dependencyAnalysisCliHelpCommand) CmdName() string                  { return "help" }
func (*dependencyAnalysisCliHelpCommand) Aliases() []string                { return []string{"h"} }
func (*dependencyAnalysisCliHelpCommand) ListedInHelp() bool               { return true }
func (c *dependencyAnalysisCliHelpCommand) Cmd() func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
	return func(*DependencyAnalysisCliInput) *DependencyAnalysisCliResult {
		return NewDependencyAnalysisCliResult([]string{c.tool.infoString()})
	}
}
func (*dependencyAnalysisCliHelpCommand) Description() string {
	return "`help` to print this command overview"
}
func (c *dependencyAnalysisCliHelpCommand) Accept(inputs []string) bool {
	return DependencyAnalysisCliCommand_Accept(c, inputs)
}

// NewDependencyAnalysisCliTool is the constructor of DependencyAnalysisCliTool.
func NewDependencyAnalysisCliTool(coreCommands []DependencyAnalysisCliCommand, extensions []DependencyAnalysisCliToolExtension,
	programHasFailures func() bool, console DependencyAnalysisCliConsole) *DependencyAnalysisCliTool {
	x := &DependencyAnalysisCliTool{
		coreCommands:       coreCommands,
		extensions:         extensions,
		programHasFailures: programHasFailures,
		console:            console,
	}
	x.helpCommand = &dependencyAnalysisCliHelpCommand{tool: x}
	x.listedCommands = rt.Prepend(x.helpCommand, x.coreCommands)
	var extCommands []DependencyAnalysisCliCommand
	for _, ext := range x.extensions {
		extCommands = append(extCommands, ext.Commands()...)
	}
	x.allCommands = rt.Concat(x.listedCommands, extCommands)
	return x
}

// CoreCommands is the constructor param val `coreCommands`.
func (x *DependencyAnalysisCliTool) CoreCommands() []DependencyAnalysisCliCommand {
	return x.coreCommands
}

// Extensions is the constructor param val `extensions`.
func (x *DependencyAnalysisCliTool) Extensions() []DependencyAnalysisCliToolExtension {
	return x.extensions
}

// Console is the constructor param val `console`.
func (x *DependencyAnalysisCliTool) Console() DependencyAnalysisCliConsole { return x.console }

// HelpCommand is the private val `helpCommand`.
func (x *DependencyAnalysisCliTool) HelpCommand() DependencyAnalysisCliCommand { return x.helpCommand }

// ListedCommands is the private val `listedCommands`.
func (x *DependencyAnalysisCliTool) ListedCommands() []DependencyAnalysisCliCommand {
	return x.listedCommands
}

// AllCommands is the private val `allCommands`.
func (x *DependencyAnalysisCliTool) AllCommands() []DependencyAnalysisCliCommand {
	return x.allCommands
}

// RunCommands is `def runCommands(commands: String): Unit`.
//
// Runs the given commands, which are separated by semicolons, in order.
func (x *DependencyAnalysisCliTool) RunCommands(commands string) {
	if len(commands) > 0 {
		for _, command := range rt.Map1(rt.JavaSplit(commands, ";"), rt.JavaTrim) {
			x.console.PrintLine(fmt.Sprintf("\n--------\nProcessing command \"%s\"...", command))
			x.run(command)
		}
	}
}

// run is `private def run(commandStr: String): Unit`.
func (x *DependencyAnalysisCliTool) run(commandStr string) {
	switch strings.ToLower(commandStr) {
	case "interactive":
		x.handleInteractiveMode()
	default:
		x.handleCommand(commandStr)
	}
}

// infoString is `private def infoString: String`.
func (x *DependencyAnalysisCliTool) infoString() string {
	var listed []string
	for _, c := range x.listedCommands {
		if c.ListedInHelp() {
			listed = append(listed, "\n\t"+c.Description())
		}
	}
	ext := ""
	if len(x.extensions) > 0 {
		ext = "\n\t"
	}
	// Scala: extensions.map(_.getInfoString("\n\t")).mkString("\n\t") +
	extInfo := rt.Map1(x.extensions, func(e DependencyAnalysisCliToolExtension) string {
		return e.GetInfoString("\n\t")
	})
	return "Enter " + strings.Join(listed, "") + ext + strings.Join(extInfo, "\n\t") + "\n\t'q' to quit"
}

// handleInteractiveMode is `private def handleInteractiveMode(): Unit`.
func (x *DependencyAnalysisCliTool) handleInteractiveMode() {
	x.console.PrintLine("Dependency Analysis Tool started.")
	x.console.PrintLine(x.infoString())
	if x.programHasFailures() {
		x.console.PrintLine("Program did not verify!")
	}
	x.runInteractiveMode()
}

// runInteractiveMode is `@tailrec private def runInteractiveMode(): Unit`.
func (x *DependencyAnalysisCliTool) runInteractiveMode() {
	for {
		continueLoop := x.runInteractiveModeStep()
		if !continueLoop {
			return
		}
	}
}

// runInteractiveModeStep is one iteration of runInteractiveMode; it reports false when the user quits.
func (x *DependencyAnalysisCliTool) runInteractiveModeStep() bool {
	return rt.TryCatch(func() bool {
		userInput := x.console.ReadLine()
		if strings.EqualFold(userInput, "q") || strings.EqualFold(userInput, "quit") {
			return false
		} else if len(userInput) > 0 {
			x.handleCommand(userInput)
		} else {
			x.console.PrintLine(x.infoString())
		}
		return true
	}, func(err error) (bool, bool) {
		// Scala catches Exception and AssertionError; NotImplementedError is another kind of Error and propagates.
		if _, ok := err.(*rt.NotImplementedError); ok {
			return false, false
		}
		x.console.PrintLine("ERROR:\n\t" + dependencyAnalysisCliToolMessage(err))
		return true, true
	}, nil)
}

// dependencyAnalysisCliToolMessage is e.getMessage.
func dependencyAnalysisCliToolMessage(err error) string {
	switch e := err.(type) {
	case interface{ GetMessage() string }:
		if e.GetMessage() == "" {
			return "null"
		}
		return e.GetMessage()
	case interface{ Message() string }:
		return e.Message()
	default:
		return err.Error()
	}
}

// handleCommand is `private def handleCommand(commandLine: String): Unit`.
func (x *DependencyAnalysisCliTool) handleCommand(commandLine string) {
	parts := rt.JavaSplit(commandLine, ">")
	if len(parts) == 0 {
		panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.lang.UnsupportedOperationException", "tail of empty array")})
	}
	exportTarget := rt.None[string]()
	if len(parts) > 1 {
		exportTarget = rt.Some(rt.JavaTrim(parts[1]))
	}
	beforeGt := commandLine
	if i := strings.IndexByte(commandLine, '>'); i >= 0 {
		beforeGt = commandLine[:i]
	}
	cmdParts := rt.JavaSplit(beforeGt, " ")
	if len(cmdParts) > 0 {
		var matched DependencyAnalysisCliCommand
		for _, c := range x.allCommands {
			if c.Accept(cmdParts) {
				matched = c
				break
			}
		}
		if matched != nil {
			x.console.Print(matched.Cmd()(NewDependencyAnalysisCliInput(cmdParts[1:], exportTarget)))
		} else {
			x.console.PrintLine(fmt.Sprintf("Unknown command %s.\n%s", commandLine, x.infoString()))
		}
		x.console.PrintLine("Done.")
	}
}
