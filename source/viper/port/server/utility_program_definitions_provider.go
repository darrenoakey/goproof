// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/utility/ProgramDefinitionsProvider.scala

package server

import (
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ProgramDefinitionsProvider interface {
	Is_ProgramDefinitionsProvider()
	Frontend_() silver.SilFrontend
	Collect(program *silver.Program) []*silver.Definition
	ReportProgramStats()
}

type ProgramDefinitionsProviderBase struct{ rt.SelfHolder }
func (b *ProgramDefinitionsProviderBase) InitProgramDefinitionsProvider(self ProgramDefinitionsProvider) { b.InitSelf(self) }
func (*ProgramDefinitionsProviderBase) Is_ProgramDefinitionsProvider() {}

func (*ProgramDefinitionsProviderBase) Collect(program *silver.Program) []*silver.Definition {
	var result []*silver.Definition
	for _, member := range program.Members() {
		switch t := member.(type) {
		case *silver.Method:
			result = append(result, silver.NewDefinition(t.Name(), silver.ViperMethod, t.Pos(), rt.None[silver.DefScope]()))
			if p, ok := t.Pos().(silver.AbstractSourcePosition); ok {
				for _, formal := range t.FormalArgs() {
					// FormalArgs widens this member's []*LocalVarDecl to []AnyLocalVarDecl.
					arg := formal.(*silver.LocalVarDecl)
					result = append(result, silver.NewDefinition(arg.Name(), silver.NewViperArgument(arg.Typ()), arg.Pos(), rt.Some[silver.DefScope](p)))
				}
				for _, arg := range t.FormalReturns() {
					result = append(result, silver.NewDefinition(arg.Name(), silver.NewViperReturnParameter(arg.Typ()), arg.Pos(), rt.Some[silver.DefScope](p)))
				}
			}
			if body, ok := t.Body().Unpack(); ok {
				result = append(result, rt.Flatten(silver.Node_DeepCollect(body, definitionScope))...)
			}

		case *silver.Function:
			result = append(result, silver.NewDefinition(t.Name(), silver.ViperFunction, t.Pos(), rt.None[silver.DefScope]()))
			if p, ok := t.Pos().(silver.AbstractSourcePosition); ok {
				for _, formal := range t.FormalArgs() {
					// FormalArgs widens this member's []*LocalVarDecl to []AnyLocalVarDecl.
					arg := formal.(*silver.LocalVarDecl)
					result = append(result, silver.NewDefinition(arg.Name(), silver.NewViperArgument(arg.Typ()), arg.Pos(), rt.Some[silver.DefScope](p)))
				}
			}
			if exp, ok := t.Body().Unpack(); ok {
				result = append(result, rt.Flatten(silver.Node_DeepCollect(exp, definitionScope))...)
			}

		case *silver.Predicate:
			result = append(result, silver.NewDefinition(t.Name(), silver.ViperPredicate, t.Pos(), rt.None[silver.DefScope]()))
			if p, ok := t.Pos().(silver.AbstractSourcePosition); ok {
				for _, formal := range t.FormalArgs() {
					// FormalArgs widens this member's []*LocalVarDecl to []AnyLocalVarDecl.
					arg := formal.(*silver.LocalVarDecl)
					result = append(result, silver.NewDefinition(arg.Name(), silver.NewViperArgument(arg.Typ()), arg.Pos(), rt.Some[silver.DefScope](p)))
				}
			}
			if exp, ok := t.Body().Unpack(); ok {
				result = append(result, rt.Flatten(silver.Node_DeepCollect(exp, definitionScope))...)
			}

		case *silver.Domain:
			result = append(result, silver.NewDefinition(t.Name(), silver.ViperDomain, t.Pos(), rt.None[silver.DefScope]()))
			if p, ok := t.Pos().(silver.AbstractSourcePosition); ok {
				for _, fn := range t.Functions() {
					result = append(result, silver.NewDefinition(fn.Name(), silver.ViperFunction, fn.Pos(), rt.Some[silver.DefScope](p)))
					if fp, ok := fn.Pos().(silver.AbstractSourcePosition); ok {
						for _, arg := range fn.FormalArgs() {
							if namedArg, ok := arg.(*silver.LocalVarDecl); ok {
								result = append(result, silver.NewDefinition(namedArg.Name(), silver.NewViperArgument(namedArg.Typ()), namedArg.Pos(), rt.Some[silver.DefScope](fp)))
							} else {
								result = append(result, silver.NewDefinition("unnamed_argument", silver.NewViperArgument(arg.Typ()), arg.Pos(), rt.Some[silver.DefScope](fp)))
							}
						}
					}
				}
				for _, ax := range t.Axioms() {
					name := ""
					if axiom, ok := ax.(*silver.NamedDomainAxiom); ok { name = axiom.Name() }
					result = append(result, silver.NewDefinition(name, silver.ViperAxiom, ax.Pos(), rt.Some[silver.DefScope](p)))
					if _, ok := ax.Pos().(silver.AbstractSourcePosition); ok {
						result = append(result, rt.Flatten(silver.Node_DeepCollect(ax.Exp(), definitionScope))...)
					}
				}
			}

		case *silver.Field:
			result = append(result, silver.NewDefinition(t.Name(), silver.NewViperField(t.Typ()), t.Pos(), rt.None[silver.DefScope]()))
		}
	}
	return result
}

func definitionScope(n silver.Node) ([]*silver.Definition, bool) {
	scope, ok := n.(interface { silver.Scope; silver.Positioned })
	if !ok { return nil, false }
	p, ok := scope.Pos().(silver.AbstractSourcePosition)
	if !ok { return nil, true }
	var result []*silver.Definition
	for _, decl := range scope.ScopedDecls() {
		if typed, ok := decl.(interface { silver.Declaration; silver.Typed }); ok {
			result = append(result, silver.NewDefinition(typed.Name(), silver.NewViperTypedLocalDefinition(typed.Typ()), typed.Pos(), rt.Some[silver.DefScope](p)))
		} else {
			result = append(result, silver.NewDefinition(decl.Name(), silver.ViperUntypedLocalDefinition, decl.Pos(), rt.Some[silver.DefScope](p)))
		}
	}
	return result, true
}

func (b *ProgramDefinitionsProviderBase) ReportProgramStats() {
	self := b.Self().(ProgramDefinitionsProvider)
	frontend := self.Frontend_()
	prog := frontend.Program().Get()
	frontend.Reporter().Report(silver.NewProgramOutlineReport(rt.Up[silver.Entity](prog.Members())))
	frontend.Reporter().Report(silver.NewProgramDefinitionsReport(self.Collect(prog)))
}
