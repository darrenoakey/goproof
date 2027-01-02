// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Program.scala

package silver

import (
    "gobra-direct/viper/deps/sourcewriterlist"
	"fmt"
	"reflect"
	"strings"

	"gobra-direct/viper/rt"
)

// Hashable is a trait for nodes that have an entity hash. Scala: trait Hashable extends Node.
type Hashable interface {
	Node
	Is_Hashable()
	// EntityHash: lazy val entityHash = CacheHelper.computeEntityHash("", this)
	EntityHash() string
}

// HashableBase holds the lazy val of Hashable; classes mixing in Hashable embed it through their base.
type HashableBase struct {
	NodeBase
	entityHash rt.Lazy[string]
}

func (*HashableBase) Is_Hashable() {}

func (b *HashableBase) EntityHash() string {
	return b.entityHash.Get(func() string { return CacheHelper.ComputeEntityHash("", b.Self().(Node)) })
}

// Program is a Silver program.
type Program struct {
	NodeBase
	DependencyAwareBase
	ScopeMixin
	domains    []*Domain
	fields     []*Field
	functions  []*Function
	predicates []*Predicate
	methods    []*Method
	extensions []ExtensionMember
    sourceProgram *scopedSourceProgramOwner
	pos        Position
	info       Info
	errT       ErrorTrafo

	domainsByName                           rt.Lazy[rt.Map[string, *Domain]]
	domainFunctionsByName                   rt.Lazy[rt.Map[string, *DomainFunc]]
	fieldsByName                            rt.Lazy[rt.Map[string, *Field]]
	functionsByName                         rt.Lazy[rt.Map[string, *Function]]
	predicatesByName                        rt.Lazy[rt.Map[string, *Predicate]]
	methodsByName                           rt.Lazy[rt.Map[string, *Method]]
	scopedDecls                             []Declaration
	magicWandStructures                     rt.Lazy[any]
	check                                   rt.Lazy[[]*ConsistencyError]
	checkMethodCallsAreValid                rt.Lazy[[]*ConsistencyError]
	checkAbstractPredicatesUsage            rt.Lazy[[]*ConsistencyError]
	checkFunctionApplicationsAreValid       rt.Lazy[[]*ConsistencyError]
	checkPredicateAccessesAreValid          rt.Lazy[[]*ConsistencyError]
	checkDomainFunctionApplicationsAreValid rt.Lazy[[]*ConsistencyError]
	checkIdentifiers                        rt.Lazy[[]*ConsistencyError]
	groundTypeInstances                     rt.Lazy[any]
	members                                 []Member
	dependencyHashMap                       rt.Lazy[rt.Map[*Method, string]]
}

// NewProgram: case class Program(domains, fields, functions, predicates, methods, extensions)(pos, info, errT).
func NewProgram(domains []*Domain, fields []*Field, functions []*Function, predicates []*Predicate, methods []*Method, extensions []ExtensionMember, pos Position, info Info, errT ErrorTrafo) *Program {
	x := &Program{domains: domains, fields: fields, functions: functions, predicates: predicates, methods: methods, extensions: extensions, pos: pos, info: info, errT: errT}
	x.InitSelf(x)
	// val scopedDecls: Seq[Declaration] =
	//   domains ++ fields ++ functions ++ predicates ++ methods ++ extensions ++
	//   domains.flatMap(d => (d.axioms.filter(_.isInstanceOf[NamedDomainAxiom])).asInstanceOf[Seq[NamedDomainAxiom]] ++ d.functions)
	x.scopedDecls = rt.Concat(
		rt.Up[Declaration](domains),
		rt.Up[Declaration](fields),
		rt.Up[Declaration](functions),
		rt.Up[Declaration](predicates),
		rt.Up[Declaration](methods),
		rt.Up[Declaration](extensions),
		rt.FlatMap(domains, func(d *Domain) []Declaration {
			named := rt.CollectType[*NamedDomainAxiom](d.Axioms())
			return rt.Concat(rt.Up[Declaration](named), rt.Up[Declaration](d.Functions()))
		}),
	)
	// val members: Seq[Member with Serializable] = domains ++ fields ++ functions ++ predicates ++ methods ++ extensions
	x.members = rt.Concat(
		rt.Up[Member](domains),
		rt.Up[Member](fields),
		rt.Up[Member](functions),
		rt.Up[Member](predicates),
		rt.Up[Member](methods),
		rt.Up[Member](extensions),
	)
	return x
}

func (x *Program) Domains() []*Domain            { return x.domains }
func (x *Program) Fields() []*Field              { return x.fields }
func (x *Program) Functions() []*Function        { return x.functions }
func (x *Program) Predicates() []*Predicate      { return x.predicates }
func (x *Program) Methods() []*Method            { return x.methods }
func (x *Program) Extensions() []ExtensionMember { return x.extensions }
func (x *Program) Pos() Position                 { return x.pos }
func (x *Program) Info() Info                    { return x.info }
func (x *Program) ErrT() ErrorTrafo              { return x.errT }

// DomainsByName: lazy val domainsByName: Map[String, Domain] = domains.map(x => (x.name, x)).toMap
func (x *Program) DomainsByName() rt.Map[string, *Domain] {
    if ScopedSourceProgramMarked(x){
        fields,known:=ScopedSourceProgramFieldsOf(x);if !known{sourceProgramNameFailure()}
        return sourceProgramNamedMap(&x.domainsByName,&x.sourceProgram.domainsNames,func()sourcewriterlist.List[*Domain]{return fields.Domains})
    }
	return x.domainsByName.Get(func() rt.Map[string, *Domain] {
		return rt.MapOf(rt.Map1(x.domains, func(d *Domain) rt.Tuple2[string, *Domain] { return rt.T2(d.Name(), d) })...)
	})
}

// DomainFunctionsByName: lazy val domainFunctionsByName = domains.flatMap(_.functions).map(x => (x.name, x)).toMap
func (x *Program) DomainFunctionsByName() rt.Map[string, *DomainFunc] {
    if ScopedSourceProgramMarked(x){
        fields,known:=ScopedSourceProgramFieldsOf(x);if !known{sourceProgramNameFailure()}
        return sourceProgramNamedMap(&x.domainFunctionsByName,&x.sourceProgram.domainFunctionsNames,func()sourcewriterlist.List[*DomainFunc]{return sourceProgramDomainFunctionList(fields)})
    }
	return x.domainFunctionsByName.Get(func() rt.Map[string, *DomainFunc] {
		fs := rt.FlatMap(x.domains, func(d *Domain) []*DomainFunc { return d.Functions() })
		return rt.MapOf(rt.Map1(fs, func(f *DomainFunc) rt.Tuple2[string, *DomainFunc] { return rt.T2(f.Name(), f) })...)
	})
}

// FieldsByName: lazy val fieldsByName: Map[String, Field] = fields.map(x => (x.name, x)).toMap
func (x *Program) FieldsByName() rt.Map[string, *Field] {
    if ScopedSourceProgramMarked(x){
        fields,known:=ScopedSourceProgramFieldsOf(x);if !known{sourceProgramNameFailure()}
        return sourceProgramNamedMap(&x.fieldsByName,&x.sourceProgram.fieldsNames,func()sourcewriterlist.List[*Field]{return fields.Fields})
    }
	return x.fieldsByName.Get(func() rt.Map[string, *Field] {
		return rt.MapOf(rt.Map1(x.fields, func(f *Field) rt.Tuple2[string, *Field] { return rt.T2(f.Name(), f) })...)
	})
}

// FunctionsByName: lazy val functionsByName: Map[String, Function] = functions.map(x => (x.name, x)).toMap
func (x *Program) FunctionsByName() rt.Map[string, *Function] {
    if ScopedSourceProgramMarked(x){
        fields,known:=ScopedSourceProgramFieldsOf(x);if !known{sourceProgramNameFailure()}
        return sourceProgramNamedMap(&x.functionsByName,&x.sourceProgram.functionsNames,func()sourcewriterlist.List[*Function]{return fields.Functions})
    }
	return x.functionsByName.Get(func() rt.Map[string, *Function] {
		return rt.MapOf(rt.Map1(x.functions, func(f *Function) rt.Tuple2[string, *Function] { return rt.T2(f.Name(), f) })...)
	})
}

// PredicatesByName: lazy val predicatesByName: Map[String, Predicate] = predicates.map(x => (x.name, x)).toMap
func (x *Program) PredicatesByName() rt.Map[string, *Predicate] {
    if ScopedSourceProgramMarked(x){
        fields,known:=ScopedSourceProgramFieldsOf(x);if !known{sourceProgramNameFailure()}
        return sourceProgramNamedMap(&x.predicatesByName,&x.sourceProgram.predicatesNames,func()sourcewriterlist.List[*Predicate]{return fields.Predicates})
    }
	return x.predicatesByName.Get(func() rt.Map[string, *Predicate] {
		return rt.MapOf(rt.Map1(x.predicates, func(p *Predicate) rt.Tuple2[string, *Predicate] { return rt.T2(p.Name(), p) })...)
	})
}

// MethodsByName: lazy val methodsByName: Map[String, Method] = methods.map(x => (x.name, x)).toMap
func (x *Program) MethodsByName() rt.Map[string, *Method] {
    if ScopedSourceProgramMarked(x){
        fields,known:=ScopedSourceProgramFieldsOf(x);if !known{sourceProgramNameFailure()}
        return sourceProgramNamedMap(&x.methodsByName,&x.sourceProgram.methodsNames,func()sourcewriterlist.List[*Method]{return fields.Methods})
    }
	return x.methodsByName.Get(func() rt.Map[string, *Method] {
		return rt.MapOf(rt.Map1(x.methods, func(m *Method) rt.Tuple2[string, *Method] { return rt.T2(m.Name(), m) })...)
	})
}

// ScopedDecls: val scopedDecls.
func (x *Program) ScopedDecls() []Declaration {
    if ScopedSourceProgramMarked(x){if _,known:=ScopedSourceProgramFieldsOf(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program scopedDecls"})}}
    return x.scopedDecls
}

// MagicWandStructures: lazy val magicWandStructures = this.deepCollect({ case wand: MagicWand => wand.structure(this) }).distinct
func (x *Program) MagicWandStructures() []*MagicWand {
    if ScopedSourceProgramMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"source Program magicWandStructures actual source getter required"})}
	return x.magicWandStructures.Get(func() any {
		return rt.Distinct(Node_DeepCollect(x, func(n Node) (*MagicWand, bool) {
			if wand, ok := n.(*MagicWand); ok {
				return wand.Structure(x, false), true
			}
			return nil, false
		}))
	}).([]*MagicWand)
}

// Check: override lazy val check.
func (x *Program) Check() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			Consistency.CheckContextDependentConsistency(x, x),
			Consistency.CheckNoFunctionRecursesViaPreconditions(x),
			x.CheckMethodCallsAreValid(),
			x.CheckFunctionApplicationsAreValid(),
			x.CheckDomainFunctionApplicationsAreValid(),
			x.CheckPredicateAccessesAreValid(),
			x.CheckAbstractPredicatesUsage(),
			x.CheckIdentifiers(),
		)
	})
}

// CheckMethodCallsAreValid: checks that formalReturns of method calls are assignable to targets, and arguments are
// assignable to formalArgs.
func (x *Program) CheckMethodCallsAreValid() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramMethodCalls(x)}
	return x.checkMethodCallsAreValid.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.methods, func(m *Method) []*ConsistencyError {
			var s []*ConsistencyError

			if actualBody, ok := m.Body().Unpack(); ok {
				for _, n := range actualBody.Iterator() {
					c, ok := n.(*MethodCall)
					if !ok {
						continue
					}
					name, args, targets := c.MethodName(), c.Args(), c.Targets()
					if existingMethod, ok := x.FindMethodOptionally(name).Unpack(); ok {
						if !Consistency.AreAssignable(rt.Up[Typed](existingMethod.FormalReturns()), rt.Up[Typed](targets)) {
							s = append(s, NewConsistencyError(fmt.Sprintf("Formal returns %s of method %s are not assignable to targets %s.", rt.Str(existingMethod.FormalReturns()), name, rt.Str(targets)), c.Pos()))
						}
						if !Consistency.AreAssignable(rt.Up[Typed](args), rt.Up[Typed](existingMethod.FormalArgs())) {
							s = append(s, NewConsistencyError(fmt.Sprintf("Arguments %s are not assignable to formal arguments %s of method %s", rt.Str(args), rt.Str(existingMethod.FormalArgs()), name), c.Pos()))
						}
					}
				}
			}

			return s
		})
	})
}

// CheckAbstractPredicatesUsage: lazy val checkAbstractPredicatesUsage = (predicates ++ functions ++ methods) flatMap checkAbstractPredicatesUsageIn
func (x *Program) CheckAbstractPredicatesUsage() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramAbstractUsage(x)}
	return x.checkAbstractPredicatesUsage.Get(func() []*ConsistencyError {
		nodes := rt.Concat(rt.Up[Node](x.predicates), rt.Up[Node](x.functions), rt.Up[Node](x.methods))
		return rt.FlatMap(nodes, func(n Node) []*ConsistencyError { return x.checkAbstractPredicatesUsageIn(n) })
	})
}

// checkAbstractPredicatesUsageIn is private def checkAbstractPredicatesUsageIn(node: Node).
func (x *Program) checkAbstractPredicatesUsageIn(node Node) []*ConsistencyError {
	var errors []*ConsistencyError

	check := func(loc *PredicateAccess, pos Position) {
		if predicate, ok := x.FindPredicateOptionally(loc.PredicateName()).Unpack(); ok {
			if predicate.Body().IsEmpty() {
				errors = append(errors, NewConsistencyError(fmt.Sprintf("Cannot unfold %s because %s  is abstract.", rt.Str(loc), loc.PredicateName()), pos))
			}
		}
	}

	Node_Visit(node, func(n Node) (struct{}, bool) {
		switch v := n.(type) {
		case *Fold:
			check(rt.As[*PredicateAccess](v.Acc().Loc()), v.Pos())
			return struct{}{}, true
		case *Unfold:
			check(rt.As[*PredicateAccess](v.Acc().Loc()), v.Pos())
			return struct{}{}, true
		case *Unfolding:
			check(rt.As[*PredicateAccess](v.Acc().Loc()), v.Pos())
			return struct{}{}, true
		}
		return struct{}{}, false
	})

	return errors
}

// CheckFunctionApplicationsAreValid: checks that the applied functions exists, that the arguments of function
// applications are assignable to formalArgs, and that the type of function applications matches with the type of
// the function definition.
func (x *Program) CheckFunctionApplicationsAreValid() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramReadCallCheck(x,true)}
	return x.checkFunctionApplicationsAreValid.Get(func() []*ConsistencyError {
		var s []*ConsistencyError
		for _, n := range x.Iterator() {
			funcApp, ok := n.(*FuncApp)
			if !ok {
				continue
			}
			name, args := funcApp.Funcname(), funcApp.Args()
			if funcDef, ok := x.FindFunctionOptionally(name).Unpack(); ok {
				if !Consistency.AreAssignable(rt.Up[Typed](args), rt.Up[Typed](funcDef.FormalArgs())) {
					s = append(s, NewConsistencyError(
						fmt.Sprintf("Function %s with formal arguments %s cannot be applied to provided arguments %s.", name, rt.Str(funcDef.FormalArgs()), rt.Str(args)),
						funcApp.Pos(),
					))
				}
				if !rt.Equal(funcApp.Typ(), funcDef.Typ()) {
					s = append(s, NewConsistencyError(
						fmt.Sprintf("No matching function %s found of return type %s, instead found with return type %s.", name, rt.Str(funcApp.Typ()), rt.Str(funcDef.Typ())),
						funcApp.Pos(),
					))
				}
			}
			// case None => // Consistency error already reported by checkIdentifiers
		}
		return s
	})
}

// CheckPredicateAccessesAreValid: checks that the predicate access arguments are assignable to formalArgs.
func (x *Program) CheckPredicateAccessesAreValid() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramReadCallCheck(x,false)}
	return x.checkPredicateAccessesAreValid.Get(func() []*ConsistencyError {
		var s []*ConsistencyError
		for _, n := range x.Iterator() {
			predAcc, ok := n.(*PredicateAccess)
			if !ok {
				continue
			}
			args, name := predAcc.Args2(), predAcc.PredicateName()
			if predDef, ok := x.FindPredicateOptionally(name).Unpack(); ok {
				if !Consistency.AreAssignable(rt.Up[Typed](args), rt.Up[Typed](predDef.FormalArgs())) {
					s = append(s, NewConsistencyError(
						fmt.Sprintf("Predicate %s with formal arguments %s cannot be used with provided arguments %s.", name, rt.Str(predDef.FormalArgs()), rt.Str(args)),
						predAcc.Pos(),
					))
				}
			}
			// case None => // Consistency error already reported by checkIdentifiers
		}
		return s
	})
}

// CheckDomainFunctionApplicationsAreValid: checks that the applied domain functions exists, that the arguments of
// function applications are assignable to formalArgs, that the type of function applications matches with the type
// of the function definition and that also the name of the domain matches.
func (x *Program) CheckDomainFunctionApplicationsAreValid() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramDomainApplicationCheck(x)}
	return x.checkDomainFunctionApplicationsAreValid.Get(func() []*ConsistencyError {
		var s []*ConsistencyError
		for _, n := range x.Iterator() {
			funcApp, ok := n.(*DomainFuncApp)
			if !ok {
				continue
			}
			name, args, typVarMap := funcApp.Funcname(), funcApp.Args(), funcApp.TypVarMap()
			funcDef, found := x.FindDomainFunctionOptionally(name).Unpack()
			if !found {
				s = append(s, NewConsistencyError(fmt.Sprintf("No domain function named %s found in the program.", name), funcApp.Pos()))
				continue
			}
			// substitute parameter types
			substituted := rt.Map1(funcDef.FormalArgs(), func(fa AnyLocalVarDecl) AnyLocalVarDecl {
				return NewUnnamedLocalVarDecl(fa.Typ().Substitute(typVarMap), fa.Pos(), NoInfo, NoTrafos)
			})
			if !Consistency.AreAssignable(rt.Up[Typed](args), rt.Up[Typed](substituted)) {
				s = append(s, NewConsistencyError(
					fmt.Sprintf("Domain function %s with formal arguments %s cannot be applied to provided arguments %s.", name, rt.Str(funcDef.FormalArgs()), rt.Str(args)),
					funcApp.Pos(),
				))
			}
			if !rt.Equal(funcApp.Typ(), funcDef.Typ().Substitute(typVarMap)) {
				s = append(s, NewConsistencyError(
					fmt.Sprintf("No matching domain function %s found of return type %s, instead found with return type %s.", name, rt.Str(funcApp.Typ()), rt.Str(funcDef.Typ())),
					funcApp.Pos(),
				))
			}
			if funcApp.DomainName() != funcDef.DomainName() {
				s = append(s, NewConsistencyError(
					fmt.Sprintf("No matching domain function %s found in domain %s, instead found in domain %s.", name, funcApp.DomainName(), funcDef.DomainName()),
					funcApp.Pos(),
				))
			}
		}
		return s
	})
}

// CheckIdentifiers: checks that all identifier declarations and uses are valid in scope.
func (x *Program) CheckIdentifiers() []*ConsistencyError {
    if ScopedSourceProgramMarked(x){return sourceProgramIdentifiers(x)}
	return x.checkIdentifiers.Get(func() []*ConsistencyError {
		return program_checkNamesInScope(x, rt.EmptyMap[string, Declaration]())
	})
}

// program_checkLocalVarUse: def checkLocalVarUse(name, n, declarationMap).
func program_checkLocalVarUse(name string, n interface {
	Positioned
	Typed
}, declarationMap rt.Map[string, Declaration]) *ConsistencyError {
	d, ok := declarationMap.Lookup(name)
	if !ok {
		return NewConsistencyError(fmt.Sprintf("Local variable %s not found.", name), n.Pos())
	}
	if lvd, ok := d.(*LocalVarDecl); ok {
		if rt.Equal(lvd.Typ(), n.Typ()) {
			return nil
		}
		return NewConsistencyError(fmt.Sprintf("No matching local variable %s found with type %s, instead found %s.", name, rt.Str(n.Typ()), rt.Str(lvd.Typ())), n.Pos())
	}
	return NewConsistencyError(fmt.Sprintf("No matching local variable %s found with type %s, instead found other identifier of type %s.", name, rt.Str(n.Typ()), program_simpleName(d)), n.Pos())
}

// program_checkNameUse is def checkNameUse[T](name, n, expected, declarationMap)(implicit tag: ClassTag[T]).
func program_checkNameUse[T any](name string, n Positioned, expected string, declarationMap rt.Map[string, Declaration]) *ConsistencyError {
	d, ok := declarationMap.Lookup(name)
	if !ok {
		return NewConsistencyError(fmt.Sprintf("No matching identifier %s found of type %s.", name, expected), n.Pos())
	}
	if _, ok := d.(T); ok {
		return nil
	}
	return NewConsistencyError(fmt.Sprintf("No matching identifier %s found of type %s, instead found of type %s.", name, expected, program_simpleName(d)), n.Pos())
}

// program_checkNameUseLabel is def checkNameUseLabel(name, n, expected, declarationMap).
func program_checkNameUseLabel(name string, n Positioned, expected string, declarationMap rt.Map[string, Declaration]) *ConsistencyError {
	if name == LabelledOldObj.LhsOldLabel() {
		return nil
	}
	d, ok := declarationMap.Lookup(name)
	if !ok {
		return NewConsistencyError(fmt.Sprintf("No matching identifier %s found of type %s.", name, expected), n.Pos())
	}
	if _, ok := d.(*Label); ok {
		return nil
	}
	return NewConsistencyError(fmt.Sprintf("No matching identifier %s found of type %s, instead found of type %s.", name, expected, program_simpleName(d)), n.Pos())
}

// program_simpleName is d.getClass.getSimpleName.
func program_simpleName(d any) string {
	return reflect.TypeOf(d).Elem().Name()
}

// program_checkNamesInScope is def checkNamesInScope(currentScope, dMap).
func program_checkNamesInScope(currentScope Scope, dMap rt.Map[string, Declaration]) []*ConsistencyError {
	newMap := rt.EmptyMap[string, Declaration]()
	var s []*ConsistencyError
	// check name declarations
	for _, l := range currentScope.ScopedDecls() {
		if !Consistency.ValidUserDefinedIdentifier(l.Name()) {
			s = append(s, NewConsistencyError(fmt.Sprintf("%s is not a valid identifier.", l.Name()), l.Pos()))
		}
		if _, dup := newMap.Lookup(l.Name()); dup {
			s = append(s, NewConsistencyError(fmt.Sprintf("Duplicate identifier `%s` found.", l.Name()), l.Pos()))
		} else {
			newMap = newMap.Updated(l.Name(), l)
		}
	}
	// Override duplicate keys in old map
	declarationMap := dMap.PlusPlus(newMap)

	// check name uses
	Visitor.VisitOpt(currentScope.(Node), Nodes.Subnodes, func(n Node) bool {
		if sc, ok := n.(Scope); ok {
			if rt.Equal(sc, currentScope) {
				return true
			}
			switch n.(type) {
			case *DomainFunc:
				s = append(s, program_checkNamesInScope(sc, rt.EmptyMap[string, Declaration]())...)
			default:
				s = append(s, program_checkNamesInScope(sc, declarationMap)...)
			}
			return false
		}
		var optionalError *ConsistencyError
		switch v := n.(type) {
		case *LocalVar:
			optionalError = program_checkLocalVarUse(v.Name(), v, declarationMap)
		case *MethodCall:
			optionalError = program_checkNameUse[*Method](v.MethodName(), v, "Method", declarationMap)
		case *FuncApp:
			optionalError = program_checkNameUse[*Function](v.Funcname(), v, "Function", declarationMap)
		case *DomainFuncApp:
			optionalError = program_checkNameUse[*DomainFunc](v.Funcname(), v, "DomainFunc", declarationMap)
		case *FieldAccess:
			optionalError = program_checkNameUse[*Field](v.Field().Name(), v, "Field", declarationMap)
		case *PredicateAccess:
			optionalError = program_checkNameUse[*Predicate](v.PredicateName(), v, "Predicate", declarationMap)
		case *Goto:
			optionalError = program_checkNameUse[*Label](v.Target(), v, "Label", declarationMap)
		case *LabelledOld:
			optionalError = program_checkNameUseLabel(v.OldLabel(), v, "Label", declarationMap)
		}
		if optionalError != nil {
			s = append(s, optionalError)
		}
		return true
	})
	return s
}

// FindFieldOptionally is def findFieldOptionally(name: String): Option[Field].
func (x *Program) FindFieldOptionally(name string) rt.Option[*Field] {
    if ScopedSourceProgramMarked(x){x.FieldsByName();return sourceProgramNameProjection(sourceProgramNameGet(&x.sourceProgram.fieldsNames,name))}
	return x.FieldsByName().Get(name)
}

// FindField is def findField(name: String): Field.
func (x *Program) FindField(name string) *Field {
    if ScopedSourceProgramMarked(x){
        x.FieldsByName();o:=sourceProgramNameGet(&x.sourceProgram.fieldsNames,name)
        if o.IsDefined(){return o.Get()}
        panic(rt.NewRuntimeException("Field name "+name+" not found in program."))
    }
	if f, ok := x.FindFieldOptionally(name).Unpack(); ok {
		return f
	}
	panic(rt.NewRuntimeException("Field name " + name + " not found in program."))
}

// FindMethodOptionally is def findMethodOptionally(name: String): Option[Method].
func (x *Program) FindMethodOptionally(name string) rt.Option[*Method] {
    if ScopedSourceProgramMarked(x){x.MethodsByName();return sourceProgramNameProjection(sourceProgramNameGet(&x.sourceProgram.methodsNames,name))}
	return x.MethodsByName().Get(name)
}

// FindMethod is def findMethod(name: String): Method.
func (x *Program) FindMethod(name string) *Method {
    if ScopedSourceProgramMarked(x){
        x.MethodsByName();o:=sourceProgramNameGet(&x.sourceProgram.methodsNames,name)
        if o.IsDefined(){return o.Get()}
        panic(rt.NewRuntimeException("Method name "+name+" not found in program."))
    }
	if m, ok := x.FindMethodOptionally(name).Unpack(); ok {
		return m
	}
	panic(rt.NewRuntimeException("Method name " + name + " not found in program."))
}

// FindFunctionOptionally is def findFunctionOptionally(name: String): Option[Function].
func (x *Program) FindFunctionOptionally(name string) rt.Option[*Function] {
    if ScopedSourceProgramMarked(x){x.FunctionsByName();return sourceProgramNameProjection(sourceProgramNameGet(&x.sourceProgram.functionsNames,name))}
	return x.FunctionsByName().Get(name)
}

// FindFunction is def findFunction(name: String): Function.
func (x *Program) FindFunction(name string) *Function {
    if ScopedSourceProgramMarked(x){
        x.FunctionsByName();o:=sourceProgramNameGet(&x.sourceProgram.functionsNames,name)
        if o.IsDefined(){return o.Get()}
        panic(rt.NewRuntimeException("Function name "+name+" not found in program."))
    }
	if f, ok := x.FindFunctionOptionally(name).Unpack(); ok {
		return f
	}
	panic(rt.NewRuntimeException("Function name " + name + " not found in program."))
}

// FindPredicateOptionally is def findPredicateOptionally(name: String): Option[Predicate].
func (x *Program) FindPredicateOptionally(name string) rt.Option[*Predicate] {
    if ScopedSourceProgramMarked(x){x.PredicatesByName();return sourceProgramNameProjection(sourceProgramNameGet(&x.sourceProgram.predicatesNames,name))}
	return x.PredicatesByName().Get(name)
}

// FindPredicate is def findPredicate(name: String): Predicate.
func (x *Program) FindPredicate(name string) *Predicate {
    if ScopedSourceProgramMarked(x){
        x.PredicatesByName();o:=sourceProgramNameGet(&x.sourceProgram.predicatesNames,name)
        if o.IsDefined(){return o.Get()}
        panic(rt.NewRuntimeException("Predicate name "+name+" not found in program."))
    }
	if p, ok := x.FindPredicateOptionally(name).Unpack(); ok {
		return p
	}
	panic(rt.NewRuntimeException("Predicate name " + name + " not found in program."))
}

// FindDomainOptionally is def findDomainOptionally(name: String): Option[Domain].
func (x *Program) FindDomainOptionally(name string) rt.Option[*Domain] {
    if ScopedSourceProgramMarked(x){x.DomainsByName();return sourceProgramNameProjection(sourceProgramNameGet(&x.sourceProgram.domainsNames,name))}
	return x.DomainsByName().Get(name)
}

// FindDomain is def findDomain(name: String): Domain.
func (x *Program) FindDomain(name string) *Domain {
    if ScopedSourceProgramMarked(x){
        x.DomainsByName();o:=sourceProgramNameGet(&x.sourceProgram.domainsNames,name)
        if o.IsDefined(){return o.Get()}
        panic(rt.NewRuntimeException("Domain name "+name+" not found in program."))
    }
	if d, ok := x.FindDomainOptionally(name).Unpack(); ok {
		return d
	}
	panic(rt.NewRuntimeException("Domain name " + name + " not found in program."))
}

// FindDomainFunctionOptionally is def findDomainFunctionOptionally(name: String): Option[DomainFunc].
func (x *Program) FindDomainFunctionOptionally(name string) rt.Option[*DomainFunc] {
    if ScopedSourceProgramMarked(x){x.DomainFunctionsByName();return sourceProgramNameProjection(sourceProgramNameGet(&x.sourceProgram.domainFunctionsNames,name))}
	return x.DomainFunctionsByName().Get(name)
}

// FindDomainFunction is def findDomainFunction(name: String): DomainFunc.
func (x *Program) FindDomainFunction(name string) *DomainFunc {
    if ScopedSourceProgramMarked(x){
        x.DomainFunctionsByName();o:=sourceProgramNameGet(&x.sourceProgram.domainFunctionsNames,name)
        if o.IsDefined(){return o.Get()}
        panic(rt.NewRuntimeException("Domain function "+name+" not found in program."))
    }
	if f, ok := x.FindDomainFunctionOptionally(name).Unpack(); ok {
		return f
	}
	panic(rt.NewRuntimeException("Domain function " + name + " not found in program."))
}

// DependencyHashMap: override lazy val dependencyHashMap: Map[Method, String].
func (x *Program) DependencyHashMap() rt.Map[*Method, string] {
	return x.dependencyHashMap.Get(func() rt.Map[*Method, string] {
		return rt.MapOf(rt.Map1(x.methods, func(m *Method) rt.Tuple2[*Method, string] {
			dependencies := m.EntityHash() + " " + strings.Join(rt.Map1(x.GetDependencies(x, m), func(h Hashable) string { return h.EntityHash() }), " ")
			return rt.T2(m, CacheHelper.BuildHash(dependencies))
		})...)
	})
}

// GetMetadata: override def getMetadata: Seq[Any] = Seq(pos, info, errT).
func (x *Program) GetMetadata() []any { return []any{x.pos, x.info, x.errT} }

// Program extends TransformableErrors.
func (*Program) Is_TransformableErrors() {}
func (x *Program) TransformError(e AbstractVerificationError) AbstractVerificationError {
	return TransformableErrors_TransformError(x, e)
}
func (x *Program) TransformReason(e ErrorReason) ErrorReason {
	return TransformableErrors_TransformReason(x, e)
}
func (x *Program) TransformNode(n ErrorNode) ErrorNode {
	return TransformableErrors_TransformNode(x, n)
}

func (x *Program) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}

func (x *Program) ProductPrefix() string { return "Program" }
func (x *Program) ProductElements() []any {
	return []any{x.domains, x.fields, x.functions, x.predicates, x.methods, x.extensions}
}
func (*Program) ConstructFrom(args []any) any {
	return NewProgram(rt.CastSeq[*Domain](args[0]), rt.CastSeq[*Field](args[1]), rt.CastSeq[*Function](args[2]), rt.CastSeq[*Predicate](args[3]), rt.CastSeq[*Method](args[4]), rt.CastSeq[ExtensionMember](args[5]), rt.As[Position](args[6]), rt.As[Info](args[7]), rt.As[ErrorTrafo](args[8]))
}

// ProgramObjT is the companion object of Program.
type ProgramObjT struct{ _ byte }

var ProgramObj = &ProgramObjT{}

// ProgramObj.defaultType = Int
func (*ProgramObjT) DefaultType() Type { return Int }

// --- Program members

// PosInfoBase holds the (pos, info, errT) constructor parameters shared by the Program members and
// declarations. It supplies the Positioned, Infoed and TransformableErrors behaviour.
type PosInfoBase struct {
	HashableBase
	pos  Position
	info Info
	errT ErrorTrafo
}

func (b *PosInfoBase) Pos() Position    { return b.pos }
func (b *PosInfoBase) Info() Info       { return b.info }
func (b *PosInfoBase) ErrT() ErrorTrafo { return b.errT }

func (*PosInfoBase) Is_TransformableErrors() {}

func (b *PosInfoBase) TransformError(e AbstractVerificationError) AbstractVerificationError {
	return TransformableErrors_TransformError(b.Self().(TransformableErrors), e)
}

func (b *PosInfoBase) TransformReason(e ErrorReason) ErrorReason {
	return TransformableErrors_TransformReason(b.Self().(TransformableErrors), e)
}

func (b *PosInfoBase) TransformNode(n ErrorNode) ErrorNode {
	return TransformableErrors_TransformNode(b.Self().(TransformableErrors), n)
}

// GetMetadata: override def getMetadata: Seq[Any] = Seq(pos, info, errT).
func (b *PosInfoBase) GetMetadata() []any { return []any{b.pos, b.info, b.errT} }

// MemberBase is the shared base of Member (Member extends Hashable with Positioned with Infoed with Scope
// with Declaration with TransformableErrors).
type MemberBase struct {
	PosInfoBase
	ScopeMixin
}

func (*MemberBase) Is_Member()      {}
func (*MemberBase) Is_Declaration() {}

// Member is the common ancestor for members of a program.
type Member interface {
	Hashable
	Is_Member()
	Declaration
	Infoed
	Scope
	TransformableErrors
	Name() string
}

// DomainMember is the common ancestor for domain members.
type DomainMember interface {
	Hashable
	Is_DomainMember()
	Positioned
	Infoed
	Scope
	TransformableErrors
	// DomainName: def domainName : String (TODO:make names qualified)
	DomainName() string
	// FreeTypeVariables: lazy val freeTypeVariables = Types.freeTypeVariables(this)
	FreeTypeVariables() rt.Set[*TypeVar]
}

// DomainMemberBase holds the lazy val freeTypeVariables of DomainMember.
type DomainMemberBase struct {
	freeTypeVariables rt.Lazy[rt.Set[*TypeVar]]
	ScopeMixin
}

func (*DomainMemberBase) Is_DomainMember() {}

// Callable is the common ancestor for things with formal arguments.
type Callable interface {
	Is_Callable()
	FormalArgs() []AnyLocalVarDecl
	Name() string
}

// FuncLike is the common ancestor for functions and domain functions.
type FuncLike interface {
	Callable
	Typed
	Is_FuncLike()
}

// Contracted is a member with a contract.
type Contracted interface {
	Member
	Is_Contracted()
	Pres() []Exp
	Posts() []Exp
}

// Resource is a common trait for resources (fields, predicates and magic wands).
type Resource interface {
	Node
	Positioned
	Infoed
	TransformableErrors
	Is_Resource()
}

// Location is a common trait for locations (fields and predicates).
type Location interface {
	Member
	Resource
	Is_Location()
}

// ExtensionMember provides the way to expand the Ast to include new Top Level declarations.
type ExtensionMember interface {
	Member
	Is_ExtensionMember()
	ExtensionSubnodes() []Node
	PrettyPrint() Cont
}

// --- Field

// Field is a field declaration.
type Field struct {
	MemberBase
	name  string
	typ   Type
	check rt.Lazy[[]*ConsistencyError]
}

func NewField(name string, typ Type, pos Position, info Info, errT ErrorTrafo) *Field {
	x := &Field{name: name, typ: typ}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (x *Field) Is_Location()                {}
func (x *Field) Is_Resource()                {}
func (x *Field) Name() string                { return x.name }
func (x *Field) Typ() Type                   { return x.typ }
func (x *Field) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *Field) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *Field) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		if !x.typ.IsConcrete() {
			return []*ConsistencyError{NewConsistencyError(fmt.Sprintf("Type of field %s must be concrete, but found %s.", x.name, rt.Str(x.typ)), x.pos)}
		}
		return nil
	})
}

// ScopedDecls: val scopedDecls = Seq() // field is a scope because it is a member; it has no locals
func (*Field) ScopedDecls() []Declaration { return nil }
func (x *Field) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (*Field) ProductPrefix() string    { return "Field" }
func (x *Field) ProductElements() []any { return []any{x.name, x.typ} }
func (*Field) ConstructFrom(args []any) any {
	return NewField(rt.As[string](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Predicate

// Predicate is a predicate declaration.
type Predicate struct {
	MemberBase
	hashCode    rt.Lazy[int32]
	name        string
	formalArgs  []*LocalVarDecl
	body        rt.Option[Exp]
	check       rt.Lazy[[]*ConsistencyError]
	scopedDecls []Declaration
    sourcePredicate *scopedSourcePredicateOwner
    sourceParsedPredicate *sourceParsedPredicateOwner
}

func NewPredicate(name string, formalArgs []*LocalVarDecl, body rt.Option[Exp], pos Position, info Info, errT ErrorTrafo) *Predicate {
	x := &Predicate{name: name, formalArgs: formalArgs, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	x.scopedDecls = rt.Up[Declaration](formalArgs)
	return x
}
func (x *Predicate) Name() string                  { return x.name }
func (x *Predicate) FormalArgs() []AnyLocalVarDecl { return rt.Up[AnyLocalVarDecl](x.formalArgs) }
func (x *Predicate) Body() rt.Option[Exp]          { return x.body }
func (x *Predicate) Is_Location()                  {}
func (x *Predicate) Is_Resource()                  {}
func (x *Predicate) Check() []*ConsistencyError {
    if sourceParsedPredicateMarked(x){return sourceParsedPredicateCheck(x)}
    if ScopedSourcePredicateMarked(x){return scopedSourcePredicateCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		var errors []*ConsistencyError
		if x.body.IsDefined() {
			errors = append(errors, Consistency.CheckNonPostContract(x.body.Get())...)
			errors = append(errors, Consistency.CheckWildcardUsage(x.body.Get(), false)...)
		}
		if x.body.IsDefined() && !Consistency.NoOld(x.body.Get()) {
			errors = append(errors, NewConsistencyError("Predicates must not contain old expressions.", x.body.Get().Pos()))
		}
		if x.body.IsDefined() && !(Consistency.NoPerm(x.body.Get()) && Consistency.NoForPerm(x.body.Get())) {
			errors = append(errors, NewConsistencyError("perm and forperm expressions are not allowed in predicate bodies", x.body.Get().Pos()))
		}
		if x.body.IsDefined() {
			// StrategyBuilder.SlimVisitor[Node]({ case m: MagicWand => errors ++= ...; case _ => }).execute(body)
			StrategyBuilder.SlimVisitor[Node](func(n Node) (struct{}, bool) {
				if m, ok := n.(*MagicWand); ok {
					errors = append(errors, NewConsistencyError("Magic wands are not supported in predicates.", m.Pos()))
				}
				return struct{}{}, true
			}).Execute(x.body.Get())
		}
		return errors
	})
}

// ScopedDecls: val scopedDecls: Seq[Declaration] = formalArgs
func (x *Predicate) ScopedDecls() []Declaration {
    if sourceParsedPredicateMarked(x){o:=sourceParsedPredicateOrPanic(x);return o.scope.Values()}
    return x.scopedDecls
}
func (x *Predicate) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (x *Predicate) IsAbstract() bool {
    if sourceParsedPredicateMarked(x){o:=sourceParsedPredicateComplete(x);return o.body.IsEmpty()}
    if ScopedSourcePredicateMarked(x){f,known:=ScopedSourcePredicateFieldsOf(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate abstract"})};return f.Body.IsEmpty()}
    return x.body.IsEmpty()
}

// GetPureFragment: def getPureFragment: Option[Exp] = body.flatMap(asPureFragment)
func (x *Predicate) GetPureFragment() rt.Option[Exp] {
    if sourceParsedPredicateMarked(x){return sourceParsedPredicateFragment(x,true)}
    if ScopedSourcePredicateMarked(x){
        result,known:=scopedSourcePredicateFragment(x,true)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate fragment"})}
        if result.IsEmpty(){return rt.None[Exp]()}
        return rt.Some(result.Get())
    }
	if e, ok := x.body.Unpack(); ok {
		return Expressions.AsPureFragment(e)
	}
	return rt.None[Exp]()
}

// GetAccessFragment: def getAccessFragment: Option[Exp] = body.flatMap(asAccessFragment)
func (x *Predicate) GetAccessFragment() rt.Option[Exp] {
    if sourceParsedPredicateMarked(x){return sourceParsedPredicateFragment(x,false)}
    if ScopedSourcePredicateMarked(x){
        result,known:=scopedSourcePredicateFragment(x,false)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate fragment"})}
        if result.IsEmpty(){return rt.None[Exp]()}
        return rt.Some(result.Get())
    }
	if e, ok := x.body.Unpack(); ok {
		return Expressions.AsAccessFragment(e)
	}
	return rt.None[Exp]()
}

// IsValid: override def isValid: Boolean.
func (x *Predicate) IsValid() bool {
    if sourceParsedPredicateMarked(x){return sourceParsedPredicateValid(x)}
    if ScopedSourcePredicateMarked(x){
        f,known:=ScopedSourcePredicateFieldsOf(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate validity owner"})}
        if f.Body.IsEmpty(){return true}
        body:=f.Body.Get()
        has,known:=sourcePredicateExists(body,func(n Node)bool{_,yes:=n.(PermExp);return yes},make(map[Node]bool))
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate validity permission"})}
        if has{return false}
        has,known=sourcePredicateExists(f.Body.Get(),func(n Node)bool{_,yes:=n.(*ForPerm);return yes},make(map[Node]bool))
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate validity forperm"})}
        return !has
    }
	if !x.body.IsDefined() {
		return true
	}
	e := x.body.Get()
	if Node_Contains2[PermExp](e) {
		return false
	}
	if Node_Contains2[*ForPerm](e) {
		return false
	}
	return true
}
func (*Predicate) ProductPrefix() string    { return "Predicate" }
func (x *Predicate) ProductElements() []any { return []any{x.name, x.formalArgs, x.body} }
func (*Predicate) ConstructFrom(args []any) any {
	return NewPredicate(rt.As[string](args[0]), rt.CastSeq[*LocalVarDecl](args[1]), rt.CastOption[Exp](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// --- Method

// Method is a method declaration.
type Method struct {
	MemberBase
	hashCode      rt.Lazy[int32]
	name          string
	formalArgs    []*LocalVarDecl
	formalReturns []*LocalVarDecl
	pres          []Exp
	posts         []Exp
	body          rt.Option[*Seqn]
	sourceOutlineVectors *scopedSourceOutlineMethodVectors
    sourceDefaultMethod *scopedSourceDefaultMethodOwner
    sourceLibraryMethod *scopedSourceLibraryMethodOwner
    sourceParsedMethod *sourceParsedMethodOwner
    sourceTerminationMethod *sourceTerminationMethodOwner
	check         rt.Lazy[[]*ConsistencyError]
	scopedDecls   []Declaration
	bodyOrAssume  rt.Lazy[*Seqn]

	checkReturnsNotUsedInPreconditions rt.Lazy[[]*ConsistencyError]
}

func NewMethod(name string, formalArgs []*LocalVarDecl, formalReturns []*LocalVarDecl, pres []Exp, posts []Exp, body rt.Option[*Seqn], pos Position, info Info, errT ErrorTrafo) *Method {
	x := &Method{name: name, formalArgs: formalArgs, formalReturns: formalReturns, pres: pres, posts: posts, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	x.scopedDecls = rt.Concat(rt.Up[Declaration](formalArgs), rt.Up[Declaration](formalReturns), rt.Up[Declaration](x.Labels()))
	return x
}
func (x *Method) Name() string                   { return x.name }
func (x *Method) FormalArgs() []AnyLocalVarDecl  { return rt.Up[AnyLocalVarDecl](x.formalArgs) }
func (x *Method) FormalReturns() []*LocalVarDecl { return x.formalReturns }
func (x *Method) Pres() []Exp                    { return x.pres }
func (x *Method) Posts() []Exp                   { return x.posts }
func (x *Method) Body() rt.Option[*Seqn]         { return x.body }
func (x *Method) Is_Contracted()                 {}
func (x *Method) Is_Callable()                   {}

// BodyOrAssumeFalse: lazy val bodyOrAssumeFalse: Seqn.
// TODO (upstream): Should not have to be a lazy val, see also the comment for method translateMemberSignature
// in file parser/Translator.scala.
func (x *Method) BodyOrAssumeFalse() *Seqn {
    if x.sourceTerminationMethod!=nil{v,k:=sourceTerminationMethodBodyOrAssume(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Method body owner"})};return v}
    if sourceParsedMethodMarked(x){return sourceParsedMethodBodyOrAssume(x)}
    if ScopedSourceLibraryMethodMarked(x){return sourceLibraryMethodAssumeFalse(x)}
    if ScopedSourceDefaultMethodMarked(x){
        f,known:=ScopedSourceDefaultMethodFieldsOf(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Method.bodyOrAssumeFalse owner"})}
        result:=x.bodyOrAssume.Get(func()*Seqn{
            if f.Body.IsDefined(){return f.Body.Get()}
            body,known:=scopedSourceNewMethodAssumeFalseBody(f)
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Method assume false body"})}
            return body
        })
        if f.Body.IsDefined(){
            if result!=f.Body.Get(){panic(SourceAnnotationInfoUnavailable{Stage:"actual cached source Method body occurrence"})}
        }else if !scopedSourceMethodAssumeFalseBodyAdmitted(result){panic(SourceAnnotationInfoUnavailable{Stage:"actual cached source Method assume false body"})}
        return result
    }
	return x.bodyOrAssume.Get(func() *Seqn {
		if actualBody, ok := x.body.Unpack(); ok {
			return actualBody
		}
		analysisInfo := MakeInfoPair.Apply(
			NewStringDependencyAnalysisSourceInfo("assume false", NoPosition),
			NewDependencyTypeInfo(DependencyTypeObj.Apply(OriginTypeObj.Internal())),
		)
		return NewSeqn(
			[]Stmt{NewInhale(NewFalseLit(NoPosition, analysisInfo, NoTrafos), NoPosition, analysisInfo, NoTrafos)},
			nil,
			NoPosition, NoInfo, NoTrafos,
		)
	})
}

// DeepCollectInBody: def deepCollectInBody[A](f: PartialFunction[Node, A]): Seq[A].
func (x *Method) DeepCollectInBody[A any](f rt.PF[Node, A]) []A {
    if x.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native body collect held"})}
	if actualBody, ok := x.body.Unpack(); ok {
		return Node_DeepCollect(actualBody, f)
	}
	return nil
}

// Labels: def labels: Seq[Label] = deepCollectInBody { case l: Label => l }
func (x *Method) Labels() []*Label {
    if x.sourceTerminationMethod!=nil{o,k:=sourceTerminationMethodFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Method labels owner"})};v,k:=sourceMethodLabelsSource(o.fields.body.Get());if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Method labels"})};return v.Values()}
    if sourceParsedMethodMarked(x){o:=sourceParsedMethodOrPanic(x);labels,known:=sourceParsedMethodBodyLabels(o.fields.Body,o.partial);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method labels"})};return labels.Values()}
    if ScopedSourceLibraryMethodMarked(x){_ = sourceLibraryMethodOrPanic(x);return sourceLibraryMethodLabels(x)}
    if ScopedSourceDefaultMethodMarked(x){
        f,known:=ScopedSourceDefaultMethodFieldsOf(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual default Method.labels source owner"})}
        labels,known:=scopedSourceDefaultMethodLabels(f.Body)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual default Method.labels source visitor"})}
        return labels.Values()
    }
	return x.DeepCollectInBody(func(n Node) (*Label, bool) {
		l, ok := n.(*Label)
		return l, ok
	})
}

// ScopedDecls: val scopedDecls: Seq[Declaration] = formalArgs ++ formalReturns ++ labels
func (x *Method) ScopedDecls() []Declaration {
    if x.sourceTerminationMethod!=nil{o,k:=sourceTerminationMethodFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Method scope owner"})};return o.scope.Values()}
    if sourceParsedMethodMarked(x){return sourceParsedMethodOrPanic(x).scope.Values()}
    if ScopedSourceLibraryMethodMarked(x){_ = sourceLibraryMethodOrPanic(x)};return x.scopedDecls
}
func (x *Method) TransitiveScopedDecls() []Declaration {
    if x.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native transitive scope held"})}
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}

// Check: override lazy val check.
func (x *Method) Check() []*ConsistencyError {
    if x.sourceTerminationMethod!=nil{v,k:=sourceTerminationMixedMethodCheck(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Method Check"})};return v.values()}
    if sourceParsedMethodMarked(x){return sourceParsedMethodCheck(x)}
    if ScopedSourceLibraryMethodMarked(x){return sourceLibraryMethodCheck(x)}
    if ScopedSourceDefaultMethodMarked(x){return scopedSourceDefaultMethodCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		var out []*ConsistencyError
		for _, p := range x.pres {
			out = append(out, Consistency.CheckPre(p)...)
		}
		for _, p := range x.posts {
			out = append(out, Consistency.CheckPost(p)...)
		}
		for _, p := range x.posts {
			if !Consistency.NoResult(p) {
				out = append(out, NewConsistencyError("Method postconditions must have no result variables.", p.Pos()))
			}
		}
		if actualBody, ok := x.body.Unpack(); ok {
			out = append(out, Consistency.CheckNoArgsReassigned(x.formalArgs, actualBody)...)
		}
		if !rt.Forall(rt.Concat(rt.Up[Typed](x.formalArgs), rt.Up[Typed](x.formalReturns)), func(d Typed) bool { return d.Typ().IsConcrete() }) {
			out = append(out, NewConsistencyError("Formal args and returns must have concrete types.", x.pos))
		}
		for _, e := range rt.Concat(x.pres, x.posts) {
			out = append(out, Consistency.CheckNoPermForpermExceptInhaleExhale(e)...)
		}
		out = append(out, x.CheckReturnsNotUsedInPreconditions()...)
		all := rt.Concat(rt.Up[Node](x.pres), rt.Up[Node](x.posts), rt.Up[Node](x.body.ToSeq()))
		for _, n := range all {
			out = append(out, Consistency.CheckWildcardUsage(n, false)...)
		}
		return out
	})
}

// CheckReturnsNotUsedInPreconditions: lazy val checkReturnsNotUsedInPreconditions.
func (x *Method) CheckReturnsNotUsedInPreconditions() []*ConsistencyError {
    if x.sourceTerminationMethod!=nil{v,k:=sourceTerminationMixedMethodReturnCheck(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Method return Check"})};return v.Values()}
    if sourceParsedMethodMarked(x){o:=sourceParsedMethodComplete(x);return sourceListMethodReturnCheck(x,o.fields,&o.returnCheck).Values()}
    if ScopedSourceLibraryMethodMarked(x){return sourceLibraryMethodReturnCheck(x,sourceLibraryMethodOrPanic(x)).Values()}
    if ScopedSourceDefaultMethodMarked(x){
        f,known:=ScopedSourceDefaultMethodFieldsOf(x);if !known{scopedSourceMethodReturnCheckUnavailable()}
        return scopedSourceMethodReturnCheck(x,f).Values()
    }
	return x.checkReturnsNotUsedInPreconditions.Get(func() []*ConsistencyError {
		varsInPreconditions := rt.FlatMap(x.pres, func(e Exp) []*LocalVar {
			return Node_DeepCollect(e, func(n Node) (*LocalVar, bool) {
				l, ok := n.(*LocalVar)
				return l, ok
			})
		})
		var s []*ConsistencyError
		for _, f := range x.formalReturns {
			for _, v := range varsInPreconditions {
				if v.Name() == f.Name() && rt.Equal(v.Typ(), f.Typ()) {
					s = append(s, NewConsistencyError(fmt.Sprintf("Return variable %s cannot be accessed in precondition.", v.Name()), v.Pos()))
				}
			}
		}
		return s
	})
}

// ToCfg: returns a control flow graph that corresponds to this method.
func (x *Method) ToCfg(simplify bool, detect bool) *SilverCfg {
    if x.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native CFG held"})}
	return CfgGenerator.MethodToCfg(x, simplify, detect)
}
func (*Method) ProductPrefix() string { return "Method" }
func (x *Method) ProductElements() []any {
    if x.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native product held"})}
	return []any{x.name, x.formalArgs, x.formalReturns, x.pres, x.posts, x.body}
}
func (x *Method) ConstructFrom(args []any) any {
    if x.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native constructor held"})}
	return NewMethod(rt.As[string](args[0]), rt.CastSeq[*LocalVarDecl](args[1]), rt.CastSeq[*LocalVarDecl](args[2]), rt.CastSeq[Exp](args[3]), rt.CastSeq[Exp](args[4]), rt.CastOption[*Seqn](args[5]), rt.As[Position](args[6]), rt.As[Info](args[7]), rt.As[ErrorTrafo](args[8]))
}

// --- Function

// Function is a function declaration.
type Function struct {
 sourcePIMixedFunction *sourcePIMixedFunctionOwner
	MemberBase
    sourcePureFunction *scopedSourcePureFunctionOwner
    sourceGlobalFunction *sourceGlobalFunctionOwner
    sourceLibraryFunction *scopedSourceLibraryFunctionOwner
    sourceParsedFunctionSignature *sourceParsedFunctionSignatureOwner
	hashCode    rt.Lazy[int32]
	name        string
	formalArgs  []*LocalVarDecl
	typ         Type
	pres        []Exp
	posts       []Exp
	body        rt.Option[Exp]
	check       rt.Lazy[[]*ConsistencyError]
	scopedDecls []Declaration
	isRecursive rt.Lazy[bool]
	isPure      rt.Lazy[bool]
}

func NewFunction(name string, formalArgs []*LocalVarDecl, typ Type, pres []Exp, posts []Exp, body rt.Option[Exp], pos Position, info Info, errT ErrorTrafo) *Function {
	x := &Function{name: name, formalArgs: formalArgs, typ: typ, pres: pres, posts: posts, body: body}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	x.scopedDecls = rt.Up[Declaration](formalArgs)
	return x
}
func (x *Function) Name() string                  { return x.name }
func (x *Function) FormalArgs() []AnyLocalVarDecl { return rt.Up[AnyLocalVarDecl](x.formalArgs) }
func (x *Function) Typ() Type                     { return x.typ }
func (x *Function) Pres() []Exp                   { return x.pres }
func (x *Function) Posts() []Exp                  { return x.posts }
func (x *Function) Body() rt.Option[Exp]          { return x.body }
func (x *Function) Is_FuncLike()                  {}
func (x *Function) Is_Contracted()                {}
func (x *Function) Is_Callable()                  {}
func (x *Function) IsSubtype(other Type) bool     { return Typed_IsSubtype(x, other) }
func (x *Function) IsSubtype2(other Typed) bool   { return Typed_IsSubtype2(x, other) }

// Check: override lazy val check.
func (x *Function) Check() []*ConsistencyError {
 if x.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function Check held"})}
    if ScopedSourceGlobalFunctionMarked(x){return sourceGlobalFunctionCheck(x)}
    if sourceParsedFunctionSignatureMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function Check"})}
    if ScopedSourceLibraryFunctionMarked(x){return sourceLibraryFunctionCheck(x)}
    if ScopedSourcePureFunctionMarked(x){return scopedSourcePureFunctionCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		var out []*ConsistencyError
		for _, p := range x.posts {
			if !Consistency.NoOld(p) {
				out = append(out, NewConsistencyError("Function post-conditions must not have old expressions.", p.Pos()))
			}
		}
		for _, e := range rt.Concat(x.pres, x.posts) {
			out = append(out, Consistency.CheckNoPermForpermExceptInhaleExhale(e)...)
		}
		for _, n := range rt.Concat(rt.Up[Node](x.pres), rt.Up[Node](x.posts), rt.Up[Node](x.body.ToSeq())) {
			out = append(out, Consistency.CheckWildcardUsage(n, true)...)
		}
		if body, ok := x.body.Unpack(); ok {
			if !body.IsSubtype(x.typ) {
				out = append(out, NewConsistencyError("Type of function body must match function type.", x.pos))
			}
		}
		for _, p := range x.posts {
			if !Consistency.NoPerm(p) || !Consistency.NoForPerm(p) {
				out = append(out, NewConsistencyError("perm and forperm expressions are not allowed in function postconditions", p.Pos()))
			}
		}
		for _, p := range x.pres {
			out = append(out, Consistency.CheckPre(p)...)
		}
		for _, p := range x.posts {
			out = append(out, Consistency.CheckPost(p)...)
		}
		for _, p := range x.posts {
			if !Consistency.NoPermissions(p) {
				out = append(out, NewConsistencyError("Function post-conditions must not contain permissions.", p.Pos()))
			}
		}
		if body, ok := x.body.Unpack(); ok {
			out = append(out, Consistency.CheckFunctionBody(body)...)
		}
		if !Consistency.NoDuplicates(x.formalArgs) {
			out = append(out, NewConsistencyError("There must be no duplicates in formal args.", x.pos))
		}
		// SlimVisitor over each precondition: magic wands are not supported in function preconditions.
		for _, pre := range x.pres {
			StrategyBuilder.SlimVisitor[Node](func(n Node) (struct{}, bool) {
				if m, ok := n.(*MagicWand); ok {
					out = append(out, NewConsistencyError("Magic wands are not supported in function's preconditions.", m.Pos()))
				}
				return struct{}{}, true
			}).Execute(pre)
		}
		return out
	})
}

// Result is the result variable of this function (without position or info): def result = Result(typ)().
func (x *Function) Result() *Result {
    if ScopedSourceLibraryFunctionMarked(x)||ScopedSourceGlobalFunctionMarked(x)||ScopedSourcePureFunctionMarked(x)||x.sourcePIMixedFunction!=nil{r,k:=sourceFunctionResult(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source Function.result owner"})};return r}
    return NewResult(x.typ, NoPosition, NoInfo, NoTrafos)
}

// IsRecursive: lazy val isRecursive: Boolean = body exists (_ existsDefined { case FuncApp(funcname, _) if name == funcname => }).
func (x *Function) IsRecursive() bool {
 if x.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function IsRecursive held"})}
    if sourceParsedFunctionSignatureMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function IsRecursive"})}
    if ScopedSourceLibraryFunctionMarked(x){return sourceLibraryFunctionRecursive(x)}
    if ScopedSourceGlobalFunctionMarked(x){
        f:=sourceGlobalFunctionOrPanic(x)
        return x.isRecursive.Get(func()bool{return !f.body.IsEmpty()})
    }
    if ScopedSourcePureFunctionMarked(x){
        f:=scopedSourceFunctionFieldsOrPanic(x)
        return x.isRecursive.Get(func()bool{
            if f.Body.IsEmpty(){return false}
            // Original body.exists then actual visitor. The selected
            // FuncApp extractor captures name/args before the guard;
            // the native existsDefined traversal remains unqualified.
            return Node_ExistsDefined(f.Body.Get(),func(n Node)(struct{},bool){
                app,ok:=n.(*FuncApp);if !ok{return struct{}{},false}
                name:=app.Funcname()
                if ScopedSourceFuncAppVectorMarked(app){
                    if _,known:=ScopedSourceFuncAppArgs(app);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function recursive FuncApp args"})}
                }else{_ = app.Args()}
                same,known:=SourceCauseStringEqual(x.name,name)
                if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function recursive name"})}
                return struct{}{},same
            })
        })
    }
	return x.isRecursive.Get(func() bool {
		if body, ok := x.body.Unpack(); ok {
			return Node_ExistsDefined(body, func(n Node) (struct{}, bool) {
				fa, ok := n.(*FuncApp)
				return struct{}{}, ok && fa.Funcname() == x.name
			})
		}
		return false
	})
}

// IsAbstract: def isAbstract = body.isEmpty
func (x *Function) IsAbstract() bool {
    if sourceParsedFunctionSignatureMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function IsAbstract"})}
    if ScopedSourceLibraryFunctionMarked(x){return sourceLibraryFunctionOrPanic(x).Body.IsEmpty()}
    if ScopedSourceGlobalFunctionMarked(x){return sourceGlobalFunctionOrPanic(x).body.IsEmpty()}
    if ScopedSourcePureFunctionMarked(x){return scopedSourceFunctionFieldsOrPanic(x).Body.IsEmpty()}
    return x.body.IsEmpty()
}

// IsPure: lazy val isPure = pres.forall(_.isPure).
func (x *Function) IsPure() bool {
 if x.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function IsPure held"})}
    if sourceParsedFunctionSignatureMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function IsPure"})}
    if ScopedSourceLibraryFunctionMarked(x){return sourceLibraryFunctionPure(x)}
    if ScopedSourceGlobalFunctionMarked(x){
        f:=sourceGlobalFunctionOrPanic(x)
        return x.isPure.Get(func()bool{
            result:=true;f.pres.Each(func(e Exp){if result{result=e.IsPure()}});return result
        })
    }
    if ScopedSourcePureFunctionMarked(x){
        f:=scopedSourceFunctionFieldsOrPanic(x)
        return x.isPure.Get(func()bool{
            for i:=0;i<f.Pres.Len();i++{if !f.Pres.At(i).IsPure(){return false}}
            return true
        })
    }
	return x.isPure.Get(func() bool {
		return rt.Forall(x.pres, func(e Exp) bool { return e.IsPure() })
	})
}

// IsValid: override def isValid: Boolean.
func (x *Function) IsValid() bool {
 if x.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function IsValid held"})}
    if sourceParsedFunctionSignatureMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function IsValid"})}
    if ScopedSourceLibraryFunctionMarked(x){return sourceLibraryFunctionValid(x)}
    if ScopedSourcePureFunctionMarked(x){return scopedSourcePureFunctionValid(x)}
	all := rt.Concat(x.pres, x.posts)
	bodyList := x.body.ToSeq()
	if rt.Exists(all, func(e Exp) bool { return Node_Contains2[*MagicWand](e) }) {
		return false
	}
	if rt.Exists(bodyList, func(e Exp) bool { return Node_Contains2[*MagicWand](e) }) {
		return false
	}
	if rt.Exists(all, func(e Exp) bool { return Node_Contains2[*CurrentPerm](e) }) {
		return false
	}
	if rt.Exists(bodyList, func(e Exp) bool { return Node_Contains2[*CurrentPerm](e) }) {
		return false
	}
	if rt.Exists(all, func(e Exp) bool { return Node_Contains2[*ForPerm](e) }) {
		return false
	}
	if rt.Exists(bodyList, func(e Exp) bool { return Node_Contains2[*ForPerm](e) }) {
		return false
	}
	return true
}

// ScopedDecls: val scopedDecls: Seq[Declaration] = formalArgs
func (x *Function) ScopedDecls() []Declaration {
 if x.sourcePIMixedFunction!=nil{o,k:=sourcePIMixedFunctionFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function scope"})};return o.scope.Values()}
    if sourceParsedFunctionSignatureMarked(x){o,known:=sourceParsedFunctionSignatureFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function scopedDecls"})};return o.scope.Values()}
    if ScopedSourceLibraryFunctionMarked(x){_ = sourceLibraryFunctionOrPanic(x)}
    if ScopedSourceGlobalFunctionMarked(x){sourceGlobalFunctionOrPanic(x)}
    return x.scopedDecls
}
func (x *Function) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (*Function) ProductPrefix() string { return "Function" }
func (x *Function) ProductElements() []any {
	return []any{x.name, x.formalArgs, x.typ, x.pres, x.posts, x.body}
}
func (*Function) ConstructFrom(args []any) any {
	return NewFunction(rt.As[string](args[0]), rt.CastSeq[*LocalVarDecl](args[1]), rt.As[Type](args[2]), rt.CastSeq[Exp](args[3]), rt.CastSeq[Exp](args[4]), rt.CastOption[Exp](args[5]), rt.As[Position](args[6]), rt.As[Info](args[7]), rt.As[ErrorTrafo](args[8]))
}

// --- Local variable declarations

// AnyLocalVarDecl is a trait for (named or unnamed) local variable declarations.
type AnyLocalVarDecl interface {
	Hashable
	Is_AnyLocalVarDecl()
	Positioned
	Infoed
	Typed
	TransformableErrors
}

// AnyLocalVarDeclBase is the shared base of local variable declarations (not Scopes).
type AnyLocalVarDeclBase struct{ PosInfoBase }

func (*AnyLocalVarDeclBase) Is_AnyLocalVarDecl() {}

// UnnamedLocalVarDecl is an unnamed local variable declaration.
type UnnamedLocalVarDecl struct {
	AnyLocalVarDeclBase
	typ Type
}

func NewUnnamedLocalVarDecl(typ Type, pos Position, info Info, errT ErrorTrafo) *UnnamedLocalVarDecl {
	x := &UnnamedLocalVarDecl{typ: typ}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (x *UnnamedLocalVarDecl) Typ() Type                   { return x.typ }
func (x *UnnamedLocalVarDecl) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *UnnamedLocalVarDecl) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*UnnamedLocalVarDecl) ProductPrefix() string         { return "UnnamedLocalVarDecl" }
func (x *UnnamedLocalVarDecl) ProductElements() []any      { return []any{x.typ} }
func (*UnnamedLocalVarDecl) ConstructFrom(args []any) any {
	return NewUnnamedLocalVarDecl(rt.As[Type](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// LocalVarDecl is a local variable declaration. Note that these are not statements in the AST, but
// rather occur as part of a method, loop, function, etc.
type LocalVarDecl struct {
	AnyLocalVarDeclBase
	name string
	typ  Type
	// lazy val localVar = LocalVar(name, typ)(pos, info, errT)
	localVar rt.Lazy[*LocalVar]
}

func NewLocalVarDecl(name string, typ Type, pos Position, info Info, errT ErrorTrafo) *LocalVarDecl {
	x := &LocalVarDecl{name: name, typ: typ}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (x *LocalVarDecl) Is_Declaration()             {}
func (x *LocalVarDecl) Name() string                { return x.name }
func (x *LocalVarDecl) Typ() Type                   { return x.typ }
func (x *LocalVarDecl) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *LocalVarDecl) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (x *LocalVarDecl) LocalVar() *LocalVar {
	return x.localVar.Get(func() *LocalVar { return NewLocalVar(x.name, x.typ, x.pos, x.info, x.errT) })
}
func (*LocalVarDecl) ProductPrefix() string    { return "LocalVarDecl" }
func (x *LocalVarDecl) ProductElements() []any { return []any{x.name, x.typ} }
func (*LocalVarDecl) ConstructFrom(args []any) any {
	return NewLocalVarDecl(rt.As[string](args[0]), rt.As[Type](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// --- Domains and domain members

// Domain is a user-defined domain.
type Domain struct {
	MemberBase
    sourceDomainVectors *scopedSourceDomainVectorOwner
    sourceDomainLists *scopedSourceDomainListOwner
    sourceDomainMixed *scopedSourceDomainMixedOwner
    sourceParsedDomainSignature *sourceParsedDomainSignatureOwner
    sourceDomainCheck sourcewriterlist.List[*ConsistencyError]
	name            string
	functions       []*DomainFunc
	axioms          []DomainAxiom
	typVars         []*TypeVar
	interpretations rt.Option[rt.Map[string, string]]
	check           rt.Lazy[[]*ConsistencyError]
}

func NewDomain(name string, functions []*DomainFunc, axioms []DomainAxiom, typVars []*TypeVar, interpretations rt.Option[rt.Map[string, string]], pos Position, info Info, errT ErrorTrafo) *Domain {
	x := &Domain{name: name, functions: functions, axioms: axioms, typVars: typVars, interpretations: interpretations}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}
func (x *Domain) Name() string                                       { return x.name }
func (x *Domain) Functions() []*DomainFunc                           { return x.functions }
func (x *Domain) Axioms() []DomainAxiom                              { return x.axioms }
func (x *Domain) TypVars() []*TypeVar                                { return x.typVars }
func (x *Domain) Interpretations() rt.Option[rt.Map[string, string]] { return x.interpretations }

// Check: override lazy val check.
func (x *Domain) Check() []*ConsistencyError {
    if scopedSourceDomainMarked(x){return scopedSourceDomainCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		if len(x.typVars) > 0 && x.interpretations.NonEmpty() {
			return []*ConsistencyError{NewConsistencyError("Interpreted domains cannot have type arguments.", x.pos)}
		}
		return nil
	})
}

// ScopedDecls: val scopedDecls = Seq()
func (x *Domain) ScopedDecls() []Declaration {
    if scopedSourceDomainMarked(x){if _,_,known:=scopedSourceDomainFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Domain scope"})};return sourcewriterlist.Nil[Declaration]().Values()}
    return nil
}
func (x *Domain) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}

// Instantiate: def instantiate(instantiateAs: DomainType, program: Program): Domain.
func (x *Domain) Instantiate(instantiateAs *DomainType, program *Program) *Domain {
	rt.Assert(instantiateAs.DomainName() == x.name && rt.Equal(instantiateAs.TypeParameters(), x.typVars), nil)
	instantiatedFunctions, instantiatedAxioms := DomainInstances.GetInstanceMembers(program, instantiateAs)
	return NewDomain(x.name, instantiatedFunctions, instantiatedAxioms, nil, rt.None[rt.Map[string, string]](), x.pos, x.info, NoTrafos)
}

// Instantiate2: def instantiate(subst: Map[TypeVar, Type], program: Program): Domain.
func (x *Domain) Instantiate2(subst rt.Map[*TypeVar, Type], program *Program) *Domain {
	return x.Instantiate(DomainTypeObj.Apply(x, subst), program)
}
func (*Domain) ProductPrefix() string { return "Domain" }
func (x *Domain) ProductElements() []any {
	return []any{x.name, x.functions, x.axioms, x.typVars, x.interpretations}
}
func (*Domain) ConstructFrom(args []any) any {
	return NewDomain(rt.As[string](args[0]), rt.CastSeq[*DomainFunc](args[1]), rt.CastSeq[DomainAxiom](args[2]), rt.CastSeq[*TypeVar](args[3]), rt.CastOption[rt.Map[string, string]](args[4]), rt.As[Position](args[5]), rt.As[Info](args[6]), rt.As[ErrorTrafo](args[7]))
}

// DomainAxiom is a domain axiom.
type DomainAxiom interface {
	DomainMember
	Is_DomainAxiom()
	Exp() Exp
}

// domainAxiomCheck is the override lazy val check of DomainAxiom, shared by the subclasses.
func domainAxiomCheck(self DomainAxiom) []*ConsistencyError {
	exp := self.Exp()
	return rt.Concat(
		statement_errIf(!Consistency.NoResult(exp), "Axioms can never contain result variables.", exp.Pos()),
		statement_errIf(!Consistency.NoOld(exp), "Axioms can never contain old expressions.", exp.Pos()),
		statement_errIf(!Consistency.NoLocationAccesses(exp), "Axioms can never contain location accesses.", exp.Pos()),
		statement_errIf(!Consistency.NoAsserting(exp), "Axioms can never contain asserting expressions.", exp.Pos()),
		statement_errIf(!exp.IsSubtype(Bool), "Axioms must be of Bool type", exp.Pos()),
		Consistency.CheckPure(exp),
	)
}

// DomainAxiomBase is the shared base of domain axioms.
type DomainAxiomBase struct {
	PosInfoBase
	DomainMemberBase
	domainName string
	check      rt.Lazy[[]*ConsistencyError]
}

func (*DomainAxiomBase) Is_DomainAxiom()      {}
func (x *DomainAxiomBase) DomainName() string { return x.domainName }
func (x *DomainAxiomBase) FreeTypeVariables() rt.Set[*TypeVar] {
	return x.freeTypeVariables.Get(func() rt.Set[*TypeVar] { return Types.FreeTypeVariables3(x.Self().(DomainMember)) })
}
func (*DomainAxiomBase) ScopedDecls() []Declaration { return nil }
func (x *DomainAxiomBase) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x.Self().(Scope), &x.ScopeMixin)
}

// NamedDomainAxiom is a named domain axiom.
type NamedDomainAxiom struct {
	DomainAxiomBase
	name string
	exp  Exp
}

func NewNamedDomainAxiom(name string, exp Exp, pos Position, info Info, domainName string, errT ErrorTrafo) *NamedDomainAxiom {
	x := &NamedDomainAxiom{name: name, exp: exp}
	x.pos, x.info, x.errT, x.domainName = pos, info, errT, domainName
	x.InitSelf(x)
	return x
}
func (x *NamedDomainAxiom) Name() string    { return x.name }
func (x *NamedDomainAxiom) Exp() Exp        { return x.exp }
func (x *NamedDomainAxiom) Is_Declaration() {}
func (x *NamedDomainAxiom) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return domainAxiomCheck(x) })
}
func (*NamedDomainAxiom) ProductPrefix() string    { return "NamedDomainAxiom" }
func (x *NamedDomainAxiom) ProductElements() []any { return []any{x.name, x.exp} }
func (*NamedDomainAxiom) ConstructFrom(args []any) any {
	return NewNamedDomainAxiom(rt.As[string](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[string](args[4]), rt.As[ErrorTrafo](args[5]))
}

// AnonymousDomainAxiom is an anonymous domain axiom.
type AnonymousDomainAxiom struct {
	DomainAxiomBase
	exp Exp
}

func NewAnonymousDomainAxiom(exp Exp, pos Position, info Info, domainName string, errT ErrorTrafo) *AnonymousDomainAxiom {
	x := &AnonymousDomainAxiom{exp: exp}
	x.pos, x.info, x.errT, x.domainName = pos, info, errT, domainName
	x.InitSelf(x)
	return x
}
func (x *AnonymousDomainAxiom) Exp() Exp { return x.exp }
func (x *AnonymousDomainAxiom) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError { return domainAxiomCheck(x) })
}
func (*AnonymousDomainAxiom) ProductPrefix() string    { return "AnonymousDomainAxiom" }
func (x *AnonymousDomainAxiom) ProductElements() []any { return []any{x.exp} }
func (*AnonymousDomainAxiom) ConstructFrom(args []any) any {
	return NewAnonymousDomainAxiom(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[string](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Substitution is the companion object of the type alias Substitution = Map[TypeVar, Type].
type SubstitutionT struct{ _ byte }

var Substitution = &SubstitutionT{}

// String: def toString(s : Substitution): String = s.mkString(",")
func (*SubstitutionT) String(s rt.Map[*TypeVar, Type]) string {
	return rt.MkString(rt.Map1(s.Entries(), func(kv rt.Tuple2[*TypeVar, Type]) string {
		return rt.Str(kv.F1) + " -> " + rt.Str(kv.F2)
	}), "", ",", "")
}

// DomainFunc is a domain function which is not a binary or unary operator.
type DomainFunc struct {
	PosInfoBase
	DomainMemberBase
    sourceDomainFunc *scopedSourceDomainFuncOwner
	name           string
	formalArgs     []AnyLocalVarDecl
	typ            Type
	unique         bool
	interpretation rt.Option[string]
	domainName     string
	check          rt.Lazy[[]*ConsistencyError]
	scopedDecls    []Declaration
}

func NewDomainFunc(name string, formalArgs []AnyLocalVarDecl, typ Type, unique bool, interpretation rt.Option[string], pos Position, info Info, domainName string, errT ErrorTrafo) *DomainFunc {
	x := &DomainFunc{name: name, formalArgs: formalArgs, typ: typ, unique: unique, interpretation: interpretation, domainName: domainName}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	x.scopedDecls = rt.Up[Declaration](rt.CollectType[*LocalVarDecl](formalArgs))
	return x
}
func (x *DomainFunc) Name() string                      { return x.name }
func (x *DomainFunc) FormalArgs() []AnyLocalVarDecl     { return x.formalArgs }
func (x *DomainFunc) Typ() Type                         { return x.typ }
func (x *DomainFunc) DomainName() string                { return x.domainName }
func (x *DomainFunc) Unique() bool                      { return x.unique }
func (x *DomainFunc) Interpretation() rt.Option[string] { return x.interpretation }
func (x *DomainFunc) Is_AbstractDomainFunc()            {}
func (x *DomainFunc) Is_FuncLike()                      {}
func (x *DomainFunc) Is_Callable()                      {}
func (x *DomainFunc) Is_Declaration()                   {}
func (x *DomainFunc) Is_DomainMember()                  {}
func (x *DomainFunc) IsSubtype(other Type) bool         { return Typed_IsSubtype(x, other) }
func (x *DomainFunc) IsSubtype2(other Typed) bool       { return Typed_IsSubtype2(x, other) }
func (x *DomainFunc) FreeTypeVariables() rt.Set[*TypeVar] {
	return x.freeTypeVariables.Get(func() rt.Set[*TypeVar] { return Types.FreeTypeVariables3(x) })
}
func (x *DomainFunc) Check() []*ConsistencyError {
    if ScopedSourceDomainFuncMarked(x){return scopedSourceDomainFuncCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		if x.unique && len(x.formalArgs) > 0 {
			return []*ConsistencyError{NewConsistencyError("Only constants, i.e. nullary domain functions can be unique.", x.pos)}
		}
		return nil
	})
}
func (x *DomainFunc) ScopedDecls() []Declaration {
    if ScopedSourceDomainFuncMarked(x){if !scopedSourceDomainFuncKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunc scopedDecls"})}}
    return x.scopedDecls
}
func (x *DomainFunc) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (*DomainFunc) ProductPrefix() string { return "DomainFunc" }
func (x *DomainFunc) ProductElements() []any {
	return []any{x.name, x.formalArgs, x.typ, x.unique, x.interpretation}
}
func (*DomainFunc) ConstructFrom(args []any) any {
	return NewDomainFunc(rt.As[string](args[0]), rt.CastSeq[AnyLocalVarDecl](args[1]), rt.As[Type](args[2]), rt.As[bool](args[3]), rt.CastOption[string](args[4]), rt.As[Position](args[5]), rt.As[Info](args[6]), rt.As[string](args[7]), rt.As[ErrorTrafo](args[8]))
}

// BackendFunc is the companion object of DomainFunc used for backend-interpreted functions.
type BackendFuncT struct{ _ byte }

var BackendFunc = &BackendFuncT{}

// Apply: def apply(name, smtName, domain, typ, formalArgs)(pos, info, errT): DomainFunc.
func (*BackendFuncT) Apply(name string, smtName string, domain string, typ Type, formalArgs []*LocalVarDecl, pos Position, info Info, errT ErrorTrafo) *DomainFunc {
	return NewDomainFunc(name, rt.Up[AnyLocalVarDecl](formalArgs), typ, false, rt.Some(smtName), pos, info, domain, errT)
}

// Unapply: def unapply(df: DomainFunc) = if (df.interpretation.isDefined) Some((name, interpretation, typ, formalArgs)) else None.
func (*BackendFuncT) Unapply(df *DomainFunc) rt.Option[rt.Tuple4[string, string, Type, []AnyLocalVarDecl]] {
	if df.Interpretation().IsDefined() {
		return rt.Some(rt.T4(df.Name(), df.Interpretation().Get(), df.Typ(), df.FormalArgs()))
	}
	return rt.None[rt.Tuple4[string, string, Type, []AnyLocalVarDecl]]()
}

// DependencyAwareBase is the implementation of the DependencyAware trait (silver utility batch).
// It is a plain struct without a SelfHolder, so that Program's SelfHolder is the only one reached.
type DependencyAwareBase struct{}

// GetDependencies: def getDependencies(p: Program, m: Method): List[Hashable].
// Program is the only DependencyAware class and always passes itself as p.
func (*DependencyAwareBase) GetDependencies(p *Program, m *Method) []Hashable {
	return DependencyAware_GetDependencies(p, p, m)
}

// builtinOpBase is the common base of the built-in operators: BuiltinDomainFunc has lazy vals
// info = NoInfo, pos = NoPosition, errT = NoTrafos. The SelfHolder is needed by TransformableErrors.
type builtinOpBase struct {
	rt.SelfHolder
 // Original Op singleton lazy fields, shared by actual operator queries.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
 prettyName rt.Lazy[string]
	// lazy val formalArgs of BinOp and UnOp
	formalArgs rt.Lazy[[]AnyLocalVarDecl]
}

func (*builtinOpBase) Is_Callable()            {}
func (*builtinOpBase) Is_FuncLike()            {}
func (*builtinOpBase) Is_AbstractDomainFunc()  {}
func (*builtinOpBase) Is_BuiltinDomainFunc()   {}
func (*builtinOpBase) Is_Op()                  {}
func (*builtinOpBase) Info() Info              { return NoInfo }
func (*builtinOpBase) Pos() Position           { return NoPosition }
func (*builtinOpBase) ErrT() ErrorTrafo        { return NoTrafos }
func (*builtinOpBase) Is_TransformableErrors() {}
func (b *builtinOpBase) TransformError(e AbstractVerificationError) AbstractVerificationError {
	return TransformableErrors_TransformError(b.Self().(TransformableErrors), e)
}
func (b *builtinOpBase) TransformReason(e ErrorReason) ErrorReason {
	return TransformableErrors_TransformReason(b.Self().(TransformableErrors), e)
}
func (b *builtinOpBase) TransformNode(n ErrorNode) ErrorNode {
	return TransformableErrors_TransformNode(b.Self().(TransformableErrors), n)
}

// Op is the common trait of built-in domain operators.
type Op interface {
	BuiltinDomainFunc
	Is_Op()
	Op() string
	Fixity() Fixity
	Priority() int
}

// BinOp is the trait for built-in binary operators.
type BinOp interface {
	Op
	Is_BinOp()
	LeftTyp() Type
	RightTyp() Type
}

// UnOp is the trait for built-in unary operators.
type UnOp interface {
	Op
	Is_UnOp()
	ExpTyp() Type
}

// BuiltinDomainFunc is the trait for built-in domain functions.
type BuiltinDomainFunc interface {
	AbstractDomainFunc
	Is_BuiltinDomainFunc()
}

// AbstractDomainFunc is the common superclass for domain functions and binary/unary operators.
type AbstractDomainFunc interface {
	FuncLike
	Positioned
	Infoed
	TransformableErrors
	Is_AbstractDomainFunc()
}

// AddOp is the built-in operator '+'.
type AddOpT struct {
	builtinOpBase
	_ byte
}

var AddOp = newAddOpT()

func newAddOpT() *AddOpT {
	x := &AddOpT{}
	x.InitSelf(x)
	return x
}

func (*AddOpT) Op() string                    { return "+" }
func (x *AddOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *AddOpT) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *AddOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*AddOpT) Typ() Type                     { return Int }
func (x *AddOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *AddOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*AddOpT) Is_BinOp()                     {}
func (*AddOpT) LeftTyp() Type                 { return Int }
func (*AddOpT) RightTyp() Type                { return Int }
func (x *AddOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*AddOpT) Is_IntBinOp() {}
func (*AddOpT) Is_IntDomainFunc() {}
func (*AddOpT) Is_LeftAssoc() {}
func (*AddOpT) Is_SumOp() {}
func (*AddOpT) ProductPrefix() string  { return "AddOp" }
func (*AddOpT) ProductElements() []any { return nil }

// SubOp is the built-in operator '-'.
type SubOpT struct {
	builtinOpBase
	_ byte
}

var SubOp = newSubOpT()

func newSubOpT() *SubOpT {
	x := &SubOpT{}
	x.InitSelf(x)
	return x
}

func (*SubOpT) Op() string                    { return "-" }
func (x *SubOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *SubOpT) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *SubOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*SubOpT) Typ() Type                     { return Int }
func (x *SubOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *SubOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*SubOpT) Is_BinOp()                     {}
func (*SubOpT) LeftTyp() Type                 { return Int }
func (*SubOpT) RightTyp() Type                { return Int }
func (x *SubOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*SubOpT) Is_IntBinOp() {}
func (*SubOpT) Is_IntDomainFunc() {}
func (*SubOpT) Is_LeftAssoc() {}
func (*SubOpT) Is_SumOp() {}
func (*SubOpT) ProductPrefix() string  { return "SubOp" }
func (*SubOpT) ProductElements() []any { return nil }

// MulOp is the built-in operator '*'.
type MulOpT struct {
	builtinOpBase
	_ byte
}

var MulOp = newMulOpT()

func newMulOpT() *MulOpT {
	x := &MulOpT{}
	x.InitSelf(x)
	return x
}

func (*MulOpT) Op() string                    { return "*" }
func (x *MulOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *MulOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *MulOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*MulOpT) Typ() Type                     { return Int }
func (x *MulOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *MulOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*MulOpT) Is_BinOp()                     {}
func (*MulOpT) LeftTyp() Type                 { return Int }
func (*MulOpT) RightTyp() Type                { return Int }
func (x *MulOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*MulOpT) Is_IntBinOp() {}
func (*MulOpT) Is_IntDomainFunc() {}
func (*MulOpT) Is_LeftAssoc() {}
func (*MulOpT) Is_ProdOp() {}
func (*MulOpT) ProductPrefix() string  { return "MulOp" }
func (*MulOpT) ProductElements() []any { return nil }

// DivOp is the built-in operator '\\'.
type DivOpT struct {
	builtinOpBase
	_ byte
}

var DivOp = newDivOpT()

func newDivOpT() *DivOpT {
	x := &DivOpT{}
	x.InitSelf(x)
	return x
}

func (*DivOpT) Op() string                    { return "\\" }
func (x *DivOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *DivOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *DivOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*DivOpT) Typ() Type                     { return Int }
func (x *DivOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *DivOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*DivOpT) Is_BinOp()                     {}
func (*DivOpT) LeftTyp() Type                 { return Int }
func (*DivOpT) RightTyp() Type                { return Int }
func (x *DivOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*DivOpT) Is_IntBinOp() {}
func (*DivOpT) Is_IntDomainFunc() {}
func (*DivOpT) Is_LeftAssoc() {}
func (*DivOpT) Is_ProdOp() {}
func (*DivOpT) ProductPrefix() string  { return "DivOp" }
func (*DivOpT) ProductElements() []any { return nil }

// ModOp is the built-in operator '%'.
type ModOpT struct {
	builtinOpBase
	_ byte
}

var ModOp = newModOpT()

func newModOpT() *ModOpT {
	x := &ModOpT{}
	x.InitSelf(x)
	return x
}

func (*ModOpT) Op() string                    { return "%" }
func (x *ModOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *ModOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *ModOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*ModOpT) Typ() Type                     { return Int }
func (x *ModOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *ModOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*ModOpT) Is_BinOp()                     {}
func (*ModOpT) LeftTyp() Type                 { return Int }
func (*ModOpT) RightTyp() Type                { return Int }
func (x *ModOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*ModOpT) Is_IntBinOp() {}
func (*ModOpT) Is_IntDomainFunc() {}
func (*ModOpT) Is_LeftAssoc() {}
func (*ModOpT) Is_ProdOp() {}
func (*ModOpT) ProductPrefix() string  { return "ModOp" }
func (*ModOpT) ProductElements() []any { return nil }

// PermAddOp is the built-in operator '+'.
type PermAddOpT struct {
	builtinOpBase
	_ byte
}

var PermAddOp = newPermAddOpT()

func newPermAddOpT() *PermAddOpT {
	x := &PermAddOpT{}
	x.InitSelf(x)
	return x
}

func (*PermAddOpT) Op() string                    { return "+" }
func (x *PermAddOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermAddOpT) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *PermAddOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*PermAddOpT) Typ() Type                     { return Perm }
func (x *PermAddOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermAddOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermAddOpT) Is_BinOp()                     {}
func (*PermAddOpT) LeftTyp() Type                 { return Perm }
func (*PermAddOpT) RightTyp() Type                { return Perm }
func (x *PermAddOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermAddOpT) Is_LeftAssoc() {}
func (*PermAddOpT) Is_PermBinOp() {}
func (*PermAddOpT) Is_PermDomainFunc() {}
func (*PermAddOpT) Is_SumOp() {}
func (*PermAddOpT) ProductPrefix() string  { return "PermAddOp" }
func (*PermAddOpT) ProductElements() []any { return nil }

// PermSubOp is the built-in operator '-'.
type PermSubOpT struct {
	builtinOpBase
	_ byte
}

var PermSubOp = newPermSubOpT()

func newPermSubOpT() *PermSubOpT {
	x := &PermSubOpT{}
	x.InitSelf(x)
	return x
}

func (*PermSubOpT) Op() string                    { return "-" }
func (x *PermSubOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermSubOpT) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *PermSubOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*PermSubOpT) Typ() Type                     { return Perm }
func (x *PermSubOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermSubOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermSubOpT) Is_BinOp()                     {}
func (*PermSubOpT) LeftTyp() Type                 { return Perm }
func (*PermSubOpT) RightTyp() Type                { return Perm }
func (x *PermSubOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermSubOpT) Is_LeftAssoc() {}
func (*PermSubOpT) Is_PermBinOp() {}
func (*PermSubOpT) Is_PermDomainFunc() {}
func (*PermSubOpT) Is_SumOp() {}
func (*PermSubOpT) ProductPrefix() string  { return "PermSubOp" }
func (*PermSubOpT) ProductElements() []any { return nil }

// PermMulOp is the built-in operator '*'.
type PermMulOpT struct {
	builtinOpBase
	_ byte
}

var PermMulOp = newPermMulOpT()

func newPermMulOpT() *PermMulOpT {
	x := &PermMulOpT{}
	x.InitSelf(x)
	return x
}

func (*PermMulOpT) Op() string                    { return "*" }
func (x *PermMulOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermMulOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *PermMulOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*PermMulOpT) Typ() Type                     { return Perm }
func (x *PermMulOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermMulOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermMulOpT) Is_BinOp()                     {}
func (*PermMulOpT) LeftTyp() Type                 { return Perm }
func (*PermMulOpT) RightTyp() Type                { return Perm }
func (x *PermMulOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermMulOpT) Is_LeftAssoc() {}
func (*PermMulOpT) Is_PermBinOp() {}
func (*PermMulOpT) Is_PermDomainFunc() {}
func (*PermMulOpT) Is_ProdOp() {}
func (*PermMulOpT) ProductPrefix() string  { return "PermMulOp" }
func (*PermMulOpT) ProductElements() []any { return nil }

// DebugPermMinOp is the built-in operator 'min'.
type DebugPermMinOpT struct {
	builtinOpBase
	_ byte
}

var DebugPermMinOp = newDebugPermMinOpT()

func newDebugPermMinOpT() *DebugPermMinOpT {
	x := &DebugPermMinOpT{}
	x.InitSelf(x)
	return x
}

func (*DebugPermMinOpT) Op() string                    { return "min" }
func (x *DebugPermMinOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *DebugPermMinOpT) Priority() int { return x.prettyPriority.Get(func()int{return 8}) }
func (x *DebugPermMinOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*DebugPermMinOpT) Typ() Type                     { return Perm }
func (x *DebugPermMinOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *DebugPermMinOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*DebugPermMinOpT) Is_BinOp()                     {}
func (*DebugPermMinOpT) LeftTyp() Type                 { return Perm }
func (*DebugPermMinOpT) RightTyp() Type                { return Perm }
func (x *DebugPermMinOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*DebugPermMinOpT) Is_LeftAssoc() {}
func (*DebugPermMinOpT) Is_PermBinOp() {}
func (*DebugPermMinOpT) Is_PermDomainFunc() {}
func (*DebugPermMinOpT) Is_SumOp() {}
func (*DebugPermMinOpT) ProductPrefix() string  { return "DebugPermMinOp" }
func (*DebugPermMinOpT) ProductElements() []any { return nil }

// IntPermMulOp is the built-in operator '*'.
type IntPermMulOpT struct {
	builtinOpBase
	_ byte
}

var IntPermMulOp = newIntPermMulOpT()

func newIntPermMulOpT() *IntPermMulOpT {
	x := &IntPermMulOpT{}
	x.InitSelf(x)
	return x
}

func (*IntPermMulOpT) Op() string                    { return "*" }
func (x *IntPermMulOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *IntPermMulOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *IntPermMulOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*IntPermMulOpT) Typ() Type                     { return Perm }
func (x *IntPermMulOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *IntPermMulOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*IntPermMulOpT) Is_BinOp()                     {}
func (*IntPermMulOpT) LeftTyp() Type                 { return Int }
func (*IntPermMulOpT) RightTyp() Type                { return Perm }
func (x *IntPermMulOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*IntPermMulOpT) Is_LeftAssoc() {}
func (*IntPermMulOpT) Is_PermDomainFunc() {}
func (*IntPermMulOpT) Is_ProdOp() {}
func (*IntPermMulOpT) ProductPrefix() string  { return "IntPermMulOp" }
func (*IntPermMulOpT) ProductElements() []any { return nil }

// PermDivOp is the built-in operator '/'.
type PermDivOpT struct {
	builtinOpBase
	_ byte
}

var PermDivOp = newPermDivOpT()

func newPermDivOpT() *PermDivOpT {
	x := &PermDivOpT{}
	x.InitSelf(x)
	return x
}

func (*PermDivOpT) Op() string                    { return "/" }
func (x *PermDivOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermDivOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *PermDivOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*PermDivOpT) Typ() Type                     { return Perm }
func (x *PermDivOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermDivOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermDivOpT) Is_BinOp()                     {}
func (*PermDivOpT) LeftTyp() Type                 { return Perm }
func (*PermDivOpT) RightTyp() Type                { return Int }
func (x *PermDivOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermDivOpT) Is_LeftAssoc() {}
func (*PermDivOpT) Is_PermDomainFunc() {}
func (*PermDivOpT) Is_ProdOp() {}
func (*PermDivOpT) ProductPrefix() string  { return "PermDivOp" }
func (*PermDivOpT) ProductElements() []any { return nil }

// FracOp is the built-in operator '/'.
type FracOpT struct {
	builtinOpBase
	_ byte
}

var FracOp = newFracOpT()

func newFracOpT() *FracOpT {
	x := &FracOpT{}
	x.InitSelf(x)
	return x
}

func (*FracOpT) Op() string                    { return "/" }
func (x *FracOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *FracOpT) Priority() int { return x.prettyPriority.Get(func()int{return 9}) }
func (x *FracOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*FracOpT) Typ() Type                     { return Perm }
func (x *FracOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *FracOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*FracOpT) Is_BinOp()                     {}
func (*FracOpT) LeftTyp() Type                 { return Int }
func (*FracOpT) RightTyp() Type                { return Int }
func (x *FracOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*FracOpT) Is_LeftAssoc() {}
func (*FracOpT) Is_PermDomainFunc() {}
func (*FracOpT) Is_ProdOp() {}
func (*FracOpT) ProductPrefix() string  { return "FracOp" }
func (*FracOpT) ProductElements() []any { return nil }

// NegOp is the built-in operator '-'.
type NegOpT struct {
	builtinOpBase
	_ byte
}

var NegOp = newNegOpT()

func newNegOpT() *NegOpT {
	x := &NegOpT{}
	x.InitSelf(x)
	return x
}

func (x *NegOpT) Op() string { return x.prettyOp.Get(func()string{return "-"}) }
func (x *NegOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *NegOpT) Priority() int { return x.prettyPriority.Get(func()int{return 10}) }
func (x *NegOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return Prefix}) }
func (*NegOpT) Typ() Type                     { return Int }
func (x *NegOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *NegOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*NegOpT) Is_UnOp()                      {}
func (*NegOpT) ExpTyp() Type                  { return Int }
func (x *NegOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("exp", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*NegOpT) Is_IntDomainFunc() {}
func (*NegOpT) ProductPrefix() string  { return "NegOp" }
func (*NegOpT) ProductElements() []any { return nil }

// PermNegOp is the built-in operator '-'.
type PermNegOpT struct {
	builtinOpBase
	_ byte
}

var PermNegOp = newPermNegOpT()

func newPermNegOpT() *PermNegOpT {
	x := &PermNegOpT{}
	x.InitSelf(x)
	return x
}

func (x *PermNegOpT) Op() string { return x.prettyOp.Get(func()string{return "-"}) }
func (x *PermNegOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermNegOpT) Priority() int { return x.prettyPriority.Get(func()int{return 10}) }
func (x *PermNegOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return Prefix}) }
func (*PermNegOpT) Typ() Type                     { return Perm }
func (x *PermNegOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermNegOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermNegOpT) Is_UnOp()                      {}
func (*PermNegOpT) ExpTyp() Type                  { return Perm }
func (x *PermNegOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("exp", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermNegOpT) Is_PermDomainFunc() {}
func (*PermNegOpT) ProductPrefix() string  { return "PermNegOp" }
func (*PermNegOpT) ProductElements() []any { return nil }

// LtOp is the built-in operator '<'.
type LtOpT struct {
	builtinOpBase
	_ byte
}

var LtOp = newLtOpT()

func newLtOpT() *LtOpT {
	x := &LtOpT{}
	x.InitSelf(x)
	return x
}

func (*LtOpT) Op() string                    { return "<" }
func (x *LtOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *LtOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *LtOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*LtOpT) Typ() Type                     { return Bool }
func (x *LtOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *LtOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*LtOpT) Is_BinOp()                     {}
func (*LtOpT) LeftTyp() Type                 { return Int }
func (*LtOpT) RightTyp() Type                { return Int }
func (x *LtOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*LtOpT) Is_BoolDomainFunc() {}
func (*LtOpT) Is_IntBinOp() {}
func (*LtOpT) Is_RelOp() {}
func (*LtOpT) ProductPrefix() string  { return "LtOp" }
func (*LtOpT) ProductElements() []any { return nil }

// LeOp is the built-in operator '<='.
type LeOpT struct {
	builtinOpBase
	_ byte
}

var LeOp = newLeOpT()

func newLeOpT() *LeOpT {
	x := &LeOpT{}
	x.InitSelf(x)
	return x
}

func (*LeOpT) Op() string                    { return "<=" }
func (x *LeOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *LeOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *LeOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*LeOpT) Typ() Type                     { return Bool }
func (x *LeOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *LeOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*LeOpT) Is_BinOp()                     {}
func (*LeOpT) LeftTyp() Type                 { return Int }
func (*LeOpT) RightTyp() Type                { return Int }
func (x *LeOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*LeOpT) Is_BoolDomainFunc() {}
func (*LeOpT) Is_IntBinOp() {}
func (*LeOpT) Is_RelOp() {}
func (*LeOpT) ProductPrefix() string  { return "LeOp" }
func (*LeOpT) ProductElements() []any { return nil }

// GtOp is the built-in operator '>'.
type GtOpT struct {
	builtinOpBase
	_ byte
}

var GtOp = newGtOpT()

func newGtOpT() *GtOpT {
	x := &GtOpT{}
	x.InitSelf(x)
	return x
}

func (*GtOpT) Op() string                    { return ">" }
func (x *GtOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *GtOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *GtOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*GtOpT) Typ() Type                     { return Bool }
func (x *GtOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *GtOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*GtOpT) Is_BinOp()                     {}
func (*GtOpT) LeftTyp() Type                 { return Int }
func (*GtOpT) RightTyp() Type                { return Int }
func (x *GtOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*GtOpT) Is_BoolDomainFunc() {}
func (*GtOpT) Is_IntBinOp() {}
func (*GtOpT) Is_RelOp() {}
func (*GtOpT) ProductPrefix() string  { return "GtOp" }
func (*GtOpT) ProductElements() []any { return nil }

// GeOp is the built-in operator '>='.
type GeOpT struct {
	builtinOpBase
	_ byte
}

var GeOp = newGeOpT()

func newGeOpT() *GeOpT {
	x := &GeOpT{}
	x.InitSelf(x)
	return x
}

func (*GeOpT) Op() string                    { return ">=" }
func (x *GeOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *GeOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *GeOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*GeOpT) Typ() Type                     { return Bool }
func (x *GeOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *GeOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*GeOpT) Is_BinOp()                     {}
func (*GeOpT) LeftTyp() Type                 { return Int }
func (*GeOpT) RightTyp() Type                { return Int }
func (x *GeOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Int, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Int, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*GeOpT) Is_BoolDomainFunc() {}
func (*GeOpT) Is_IntBinOp() {}
func (*GeOpT) Is_RelOp() {}
func (*GeOpT) ProductPrefix() string  { return "GeOp" }
func (*GeOpT) ProductElements() []any { return nil }

// PermLtOp is the built-in operator '<'.
type PermLtOpT struct {
	builtinOpBase
	_ byte
}

var PermLtOp = newPermLtOpT()

func newPermLtOpT() *PermLtOpT {
	x := &PermLtOpT{}
	x.InitSelf(x)
	return x
}

func (*PermLtOpT) Op() string                    { return "<" }
func (x *PermLtOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermLtOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *PermLtOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*PermLtOpT) Typ() Type                     { return Bool }
func (x *PermLtOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermLtOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermLtOpT) Is_BinOp()                     {}
func (*PermLtOpT) LeftTyp() Type                 { return Perm }
func (*PermLtOpT) RightTyp() Type                { return Perm }
func (x *PermLtOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermLtOpT) Is_BoolDomainFunc() {}
func (*PermLtOpT) Is_PermBinOp() {}
func (*PermLtOpT) Is_RelOp() {}
func (*PermLtOpT) ProductPrefix() string  { return "PermLtOp" }
func (*PermLtOpT) ProductElements() []any { return nil }

// PermLeOp is the built-in operator '<='.
type PermLeOpT struct {
	builtinOpBase
	_ byte
}

var PermLeOp = newPermLeOpT()

func newPermLeOpT() *PermLeOpT {
	x := &PermLeOpT{}
	x.InitSelf(x)
	return x
}

func (*PermLeOpT) Op() string                    { return "<=" }
func (x *PermLeOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermLeOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *PermLeOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*PermLeOpT) Typ() Type                     { return Bool }
func (x *PermLeOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermLeOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermLeOpT) Is_BinOp()                     {}
func (*PermLeOpT) LeftTyp() Type                 { return Perm }
func (*PermLeOpT) RightTyp() Type                { return Perm }
func (x *PermLeOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermLeOpT) Is_BoolDomainFunc() {}
func (*PermLeOpT) Is_PermBinOp() {}
func (*PermLeOpT) Is_RelOp() {}
func (*PermLeOpT) ProductPrefix() string  { return "PermLeOp" }
func (*PermLeOpT) ProductElements() []any { return nil }

// PermGtOp is the built-in operator '>'.
type PermGtOpT struct {
	builtinOpBase
	_ byte
}

var PermGtOp = newPermGtOpT()

func newPermGtOpT() *PermGtOpT {
	x := &PermGtOpT{}
	x.InitSelf(x)
	return x
}

func (*PermGtOpT) Op() string                    { return ">" }
func (x *PermGtOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermGtOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *PermGtOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*PermGtOpT) Typ() Type                     { return Bool }
func (x *PermGtOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermGtOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermGtOpT) Is_BinOp()                     {}
func (*PermGtOpT) LeftTyp() Type                 { return Perm }
func (*PermGtOpT) RightTyp() Type                { return Perm }
func (x *PermGtOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermGtOpT) Is_BoolDomainFunc() {}
func (*PermGtOpT) Is_PermBinOp() {}
func (*PermGtOpT) Is_RelOp() {}
func (*PermGtOpT) ProductPrefix() string  { return "PermGtOp" }
func (*PermGtOpT) ProductElements() []any { return nil }

// PermGeOp is the built-in operator '>='.
type PermGeOpT struct {
	builtinOpBase
	_ byte
}

var PermGeOp = newPermGeOpT()

func newPermGeOpT() *PermGeOpT {
	x := &PermGeOpT{}
	x.InitSelf(x)
	return x
}

func (*PermGeOpT) Op() string                    { return ">=" }
func (x *PermGeOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *PermGeOpT) Priority() int { return x.prettyPriority.Get(func()int{return 7}) }
func (x *PermGeOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(NonAssociative)}) }
func (*PermGeOpT) Typ() Type                     { return Bool }
func (x *PermGeOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *PermGeOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*PermGeOpT) Is_BinOp()                     {}
func (*PermGeOpT) LeftTyp() Type                 { return Perm }
func (*PermGeOpT) RightTyp() Type                { return Perm }
func (x *PermGeOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Perm, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Perm, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*PermGeOpT) Is_BoolDomainFunc() {}
func (*PermGeOpT) Is_PermBinOp() {}
func (*PermGeOpT) Is_RelOp() {}
func (*PermGeOpT) ProductPrefix() string  { return "PermGeOp" }
func (*PermGeOpT) ProductElements() []any { return nil }

// OrOp is the built-in operator '||'.
type OrOpT struct {
	builtinOpBase
	_ byte
}

var OrOp = newOrOpT()

func newOrOpT() *OrOpT {
	x := &OrOpT{}
	x.InitSelf(x)
	return x
}

func (x *OrOpT) Op() string { return x.prettyOp.Get(func()string{return "||"}) }
func (x *OrOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *OrOpT) Priority() int { return x.prettyPriority.Get(func()int{return 4}) }
func (x *OrOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*OrOpT) Typ() Type                     { return Bool }
func (x *OrOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *OrOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*OrOpT) Is_BinOp()                     {}
func (*OrOpT) LeftTyp() Type                 { return Bool }
func (*OrOpT) RightTyp() Type                { return Bool }
func (x *OrOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Bool, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Bool, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*OrOpT) Is_BoolBinOp() {}
func (*OrOpT) Is_BoolDomainFunc() {}
func (*OrOpT) Is_LeftAssoc() {}
func (*OrOpT) ProductPrefix() string  { return "OrOp" }
func (*OrOpT) ProductElements() []any { return nil }

// AndOp is the built-in operator '&&'.
type AndOpT struct {
	builtinOpBase
	_ byte
}

var AndOp = newAndOpT()

func newAndOpT() *AndOpT {
	x := &AndOpT{}
	x.InitSelf(x)
	return x
}

func (x *AndOpT) Op() string { return x.prettyOp.Get(func()string{return "&&"}) }
func (x *AndOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *AndOpT) Priority() int { return x.prettyPriority.Get(func()int{return 5}) }
func (x *AndOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(LeftAssociative)}) }
func (*AndOpT) Typ() Type                     { return Bool }
func (x *AndOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *AndOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*AndOpT) Is_BinOp()                     {}
func (*AndOpT) LeftTyp() Type                 { return Bool }
func (*AndOpT) RightTyp() Type                { return Bool }
func (x *AndOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Bool, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Bool, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*AndOpT) Is_BoolBinOp() {}
func (*AndOpT) Is_BoolDomainFunc() {}
func (*AndOpT) Is_LeftAssoc() {}
func (*AndOpT) ProductPrefix() string  { return "AndOp" }
func (*AndOpT) ProductElements() []any { return nil }

// ImpliesOp is the built-in operator '==>'.
type ImpliesOpT struct {
	builtinOpBase
	_ byte
}

var ImpliesOp = newImpliesOpT()

func newImpliesOpT() *ImpliesOpT {
	x := &ImpliesOpT{}
	x.InitSelf(x)
	return x
}

func (x *ImpliesOpT) Op() string { return x.prettyOp.Get(func()string{return "==>"}) }
func (x *ImpliesOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *ImpliesOpT) Priority() int { return x.prettyPriority.Get(func()int{return 2}) }
func (x *ImpliesOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(RightAssociative)}) }
func (*ImpliesOpT) Typ() Type                     { return Bool }
func (x *ImpliesOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *ImpliesOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*ImpliesOpT) Is_BinOp()                     {}
func (*ImpliesOpT) LeftTyp() Type                 { return Bool }
func (*ImpliesOpT) RightTyp() Type                { return Bool }
func (x *ImpliesOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Bool, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Bool, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*ImpliesOpT) Is_BoolBinOp() {}
func (*ImpliesOpT) Is_BoolDomainFunc() {}
func (*ImpliesOpT) ProductPrefix() string  { return "ImpliesOp" }
func (*ImpliesOpT) ProductElements() []any { return nil }

// NotOp is the built-in operator '!'.
type NotOpT struct {
	builtinOpBase
	_ byte
}

var NotOp = newNotOpT()

func newNotOpT() *NotOpT {
	x := &NotOpT{}
	x.InitSelf(x)
	return x
}

func (x *NotOpT) Op() string { return x.prettyOp.Get(func()string{return "!"}) }
func (x *NotOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *NotOpT) Priority() int { return x.prettyPriority.Get(func()int{return 10}) }
func (x *NotOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return Prefix}) }
func (*NotOpT) Typ() Type                     { return Bool }
func (x *NotOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *NotOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*NotOpT) Is_UnOp()                      {}
func (*NotOpT) ExpTyp() Type                  { return Bool }
func (x *NotOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("exp", Bool, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*NotOpT) Is_BoolDomainFunc() {}
func (*NotOpT) ProductPrefix() string  { return "NotOp" }
func (*NotOpT) ProductElements() []any { return nil }

// GroundTypeInstances: lazy val groundTypeInstances = DomainInstances.findNecessaryTypeInstances(this)
func (x *Program) GroundTypeInstances() rt.Set[Type] {
    if ScopedSourceProgramMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"source Program groundTypeInstances actual source getter required"})}
	return x.groundTypeInstances.Get(func() any {
		return DomainInstances.FindNecessaryTypeInstances(x, 1)
	}).(rt.Set[Type])
}

// Members: val members: Seq[Member with Serializable] = domains ++ fields ++ functions ++
// predicates ++ methods ++ extensions
func (x *Program) Members() []Member {
    if ScopedSourceProgramMarked(x){if _,known:=ScopedSourceProgramFieldsOf(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program members"})}}
    return x.members
}

// HashCode of Predicate/Method/Function: cached, because the hash covers the whole body.
// override lazy val hashCode: Int = scala.runtime.ScalaRunTime._hashCode(this)
func (x *Predicate) HashCode() int32 {
    if sourceParsedPredicateMarked(x){return sourceParsedPredicateHashCode(x)}
    if ScopedSourcePredicateMarked(x){
        f,known:=ScopedSourcePredicateFieldsOf(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate hash owner"})}
        return x.hashCode.Get(func()int32{
            h,known:=scopedSourcePredicateHash(x,f)
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate hash product"})}
            return int32(h)
        })
    }
	return x.hashCode.Get(func() int32 { return rt.ProductHash(x) })
}
func (x *Method) HashCode() int32 {
    if x.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method hash held"})}
    if sourceParsedMethodMarked(x){o:=sourceParsedMethodComplete(x);return x.hashCode.Get(func()int32{h,known:=sourceLibraryMethodHash(x,o.fields);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method hash"})};return int32(h)})}
    if ScopedSourceLibraryMethodMarked(x){f:=sourceLibraryMethodOrPanic(x);return x.hashCode.Get(func()int32{h,known:=sourceLibraryMethodHash(x,f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method hash"})};return int32(h)})}
    if ScopedSourceDefaultMethodMarked(x){
        f,known:=ScopedSourceDefaultMethodFieldsOf(x)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source default Method hashCode owner"})}
        return x.hashCode.Get(func()int32{
            h,known:=scopedSourceDefaultMethodHash(x,f)
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source default Method hashCode product"})}
            return int32(h)
        })
    }
	return x.hashCode.Get(func() int32 { return rt.ProductHash(x) })
}
func (x *Function) HashCode() int32 {
 if x.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function HashCode held"})}
    if sourceParsedFunctionSignatureMarked(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function HashCode"})}
    if ScopedSourceLibraryFunctionMarked(x){
        f:=sourceLibraryFunctionOrPanic(x)
        return x.hashCode.Get(func()int32{h,known:=sourceLibraryFunctionHash(x,f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function hash"})};return int32(h)})
    }
    if ScopedSourceGlobalFunctionMarked(x){
        f,known:=scopedSourceGlobalFunctionFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global Function hash owner"})}
        return x.hashCode.Get(func()int32{
            h,known:=sourceGlobalFunctionHash(f);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global Function hash"})};return int32(h)
        })
    }
    if ScopedSourcePureFunctionMarked(x){
        f:=scopedSourceFunctionFieldsOrPanic(x)
        return x.hashCode.Get(func()int32{
            h,known:=scopedSourcePureFunctionHash(x,f)
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function hashCode product"})}
            return int32(h)
        })
    }
	return x.hashCode.Get(func() int32 { return rt.ProductHash(x) })
}

// IntDomainFunc, BoolDomainFunc and PermDomainFunc are the traits of domain functions with a
// fixed result type; the built-in operator case objects carry the corresponding Typ() directly.
type IntDomainFunc interface {
	AbstractDomainFunc
	Is_IntDomainFunc()
	Typ() Type
}

type BoolDomainFunc interface {
	AbstractDomainFunc
	Is_BoolDomainFunc()
	Typ() Type
}

type PermDomainFunc interface {
	AbstractDomainFunc
	Is_PermDomainFunc()
	Typ() Type
}

// LeftAssoc is the trait of left associative operators.
type LeftAssoc interface {
	Is_LeftAssoc()
	Fixity() Fixity
}

// IntBinOp / BoolBinOp / PermBinOp are the traits of binary operators over Int/Bool/Perm.
type IntBinOp interface {
	BinOp
	Is_IntBinOp()
	LeftTyp() Type
	RightTyp() Type
}

type BoolBinOp interface {
	BinOp
	Is_BoolBinOp()
	LeftTyp() Type
	RightTyp() Type
}

type PermBinOp interface {
	BinOp
	Is_PermBinOp()
	LeftTyp() Type
	RightTyp() Type
}

// SumOp / ProdOp / RelOp are the common interfaces of sum, product and relational operators.
type SumOp interface {
	LeftAssoc
	Is_SumOp()
	Op() string
	Priority() int
}

type ProdOp interface {
	LeftAssoc
	Is_ProdOp()
	Op() string
	Priority() int
}

type RelOp interface {
	BoolDomainFunc
	Is_RelOp()
	Op() string
	Priority() int
	Fixity() Fixity
}

// MagicWandOpT is the case object MagicWandOp extends BoolBinOp with AbstractDomainFunc with Resource.
// It embeds NodeBase for the Node/Rewritable protocol and supplies the operator protocol directly,
// since Op's BuiltinDomainFunc only inherits the Positioned/Infoed/TransformableErrors behaviour.
type MagicWandOpT struct {
 // Actual Resource singleton owns its separate original Op lazy fields.
 prettyPriority rt.Lazy[int]
 prettyFixity rt.Lazy[Fixity]
 prettyOp rt.Lazy[string]
 prettyName rt.Lazy[string]
	NodeBase
	formalArgs rt.Lazy[[]AnyLocalVarDecl]
}

// MagicWandOp is the singleton value of the case object MagicWandOp.
var MagicWandOp = newMagicWandOpT()

func newMagicWandOpT() *MagicWandOpT {
	x := &MagicWandOpT{}
	x.InitSelf(x)
	return x
}

func (*MagicWandOpT) Is_Callable()            {}
func (*MagicWandOpT) Is_FuncLike()            {}
func (*MagicWandOpT) Is_AbstractDomainFunc()  {}
func (*MagicWandOpT) Is_BuiltinDomainFunc()   {}
func (*MagicWandOpT) Is_Op()                  {}
func (*MagicWandOpT) Is_BinOp()               {}
func (*MagicWandOpT) Is_BoolBinOp()           {}
func (*MagicWandOpT) Is_Resource()            {}
func (*MagicWandOpT) Is_TransformableErrors() {}
func (*MagicWandOpT) Info() Info              { return NoInfo }
func (*MagicWandOpT) Pos() Position           { return NoPosition }
func (*MagicWandOpT) ErrT() ErrorTrafo        { return NoTrafos }
func (b *MagicWandOpT) TransformError(e AbstractVerificationError) AbstractVerificationError {
	return TransformableErrors_TransformError(b, e)
}
func (b *MagicWandOpT) TransformReason(e ErrorReason) ErrorReason {
	return TransformableErrors_TransformReason(b, e)
}
func (b *MagicWandOpT) TransformNode(n ErrorNode) ErrorNode {
	return TransformableErrors_TransformNode(b, n)
}
func (x *MagicWandOpT) Op() string { return x.prettyOp.Get(func()string{return "--*"}) }
func (x *MagicWandOpT) Name() string { return x.prettyName.Get(func()string{return x.Op()}) }
func (x *MagicWandOpT) Priority() int { return x.prettyPriority.Get(func()int{return 3}) }
func (x *MagicWandOpT) Fixity() Fixity { return x.prettyFixity.Get(func()Fixity{return NewInfix(RightAssociative)}) }
func (*MagicWandOpT) Typ() Type                     { return Wand }
func (x *MagicWandOpT) IsSubtype(other Type) bool   { return Typed_IsSubtype(x, other) }
func (x *MagicWandOpT) IsSubtype2(other Typed) bool { return Typed_IsSubtype2(x, other) }
func (*MagicWandOpT) LeftTyp() Type                 { return Bool }
func (*MagicWandOpT) RightTyp() Type                { return Bool }
func (x *MagicWandOpT) FormalArgs() []AnyLocalVarDecl {
	return x.formalArgs.Get(func() []AnyLocalVarDecl {
		return []AnyLocalVarDecl{NewLocalVarDecl("left", Bool, NoPosition, NoInfo, NoTrafos), NewLocalVarDecl("right", Bool, NoPosition, NoInfo, NoTrafos)}
	})
}
func (*MagicWandOpT) ProductPrefix() string        { return "MagicWandOp" }
func (*MagicWandOpT) ProductElements() []any       { return nil }
func (*MagicWandOpT) ConstructFrom(args []any) any { return MagicWandOp }
