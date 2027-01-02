// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/Resolver.scala

package silver

import (
	"fmt"
	"os"
	"strings"

	"gobra-direct/viper/rt"
)

// Resolver is the case class Resolver(p: PProgram): a resolver and type-checker for the intermediate Viper AST.
type Resolver struct {
	p           *PProgram
	names       *NameAnalyser
	typechecker *TypeChecker
}

func NewResolver(p *PProgram) *Resolver {
    if sourcePProgramMarked(p){
        if _,k:=sourcePProgramFields(p);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual marked Resolver program"})}
        names,k:=newSourceNameAnalyser();if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Resolver NameAnalyser constructor"})}
        return &Resolver{p:p,names:names,typechecker:NewTypeChecker(names)}
    }
    names := NewNameAnalyser()
	return &Resolver{p: p, names: names, typechecker: NewTypeChecker(names)}
}

// InitResolver runs the constructor of Resolver(p) for a subclass that overrides val typechecker. The type checker
// dispatches its overridden members through its own self reference, see InitTypeChecker.
func (x *Resolver) InitResolver(p *PProgram, typechecker *TypeChecker) {
    if sourcePProgramMarked(p){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Resolver subclass typechecker owner held"})}
	x.p = p
	x.names = NewNameAnalyser()
	x.typechecker = typechecker
}
func (x *Resolver) P() *PProgram            { return x.p }
func (x *Resolver) Names() *NameAnalyser    { return x.names }
func (x *Resolver) Typechecker() *TypeChecker { return x.typechecker }
func (*Resolver) ProductPrefix() string     { return "Resolver" }
func (x *Resolver) ProductElements() []any  { return []any{x.p} }

// Run is def run(warnAboutFunctionPermAmounts: Boolean): Option[PProgram].
func (x *Resolver) Run(warnAboutFunctionPermAmounts bool) rt.Option[*PProgram] {
    if sourcePProgramMarked(x.p){
        result,known:=sourceResolverRun(x,warnAboutFunctionPermAmounts)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Resolver.run selected typechecker"})}
        return sourcePDelimitedProjection(result)
    }
    nameSuccess := x.names.Run(x.p)
	// Run typechecker even if name resolution failed, to add more information to the
	// program, and report any other errors. A name resolution error should not cause
	// a typechecker error however!
	typeckSuccess := rt.TryCatch(func() bool {
		return x.typechecker.Run(x.p, warnAboutFunctionPermAmounts)
	}, func(e error) (bool, bool) {
		// TODO: remove this try/catch once all assumptions that
		// name resolution succeeded are removed from the type checker
		// The frames of package rt stand for the frames of the Scala library (class names starting with "scala").
		frame := rt.Find(rt.StackTraceOf(e), func(f string) bool {
			return !strings.HasPrefix(f, "gobra-direct/viper/rt.")
		}).GetOrElse(func() string { return "" })
		msg := fmt.Sprintf("internal error during typechecking. Please file a bug report at https://github.com/viperproject/silver. Error \"%s\" at \"%s\"", rt.Str(e), frame)
		x.typechecker.messages = rt.Concat(x.typechecker.messages, FastMessaging.Message(x.p, msg, true, true))
		rt.PrintStackTrace(os.Stderr, e)
		return false, true
	}, nil)
	if nameSuccess && typeckSuccess {
		return rt.Some(x.p)
	}
	return rt.None[*PProgram]()
}

// Messages is def messages = names.messages ++ typechecker.messages.
func (x *Resolver) Messages() []*FastMessage {
    if sourcePProgramMarked(x.p){
        result,known:=sourceResolverMessages(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Resolver.messages"})}
        return result.Values()
    }
    return rt.Concat(x.names.Messages(), x.typechecker.Messages()) // ++ Consistency.messages // shouldn't be needed - Consistency errors should be generated only in later phases.
}

// TypeChecker is the case class TypeChecker(names: NameAnalyser): performs type-checking and sets the type of all typed nodes.
type TypeChecker struct {
    sourceChecker *sourceTypeCheckerOwner
	self                         TypeCheckerOverridable // receives the calls that a subclass may override
	names                        *NameAnalyser
	curMember                    PScope
	curFunction                  *PFunction
	resultAllowed                bool
	permBan                      rt.Option[string]
	warnAboutFunctionPermAmounts bool
	// to record error messages
	messages []*FastMessage
}

func NewTypeChecker(names *NameAnalyser) *TypeChecker {
    if names!=nil&&names.sourceNames!=nil{
        x,k:=newSourceTypeChecker(names);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker constructor"})};return x
    }
	x := &TypeChecker{}
	x.InitTypeChecker(x, names)
	return x
}

// TypeCheckerOverridable lists the members of TypeChecker that Silicon's DebugTypeChecker overrides.
type TypeCheckerOverridable interface {
	CheckInternal(exp PExp)
}

// InitTypeChecker runs the constructor of TypeChecker(names) for the complete object self.
func (x *TypeChecker) InitTypeChecker(self TypeCheckerOverridable, names *NameAnalyser) {
    if x.sourceChecker!=nil||names!=nil&&names.sourceNames!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker subclass/reinitialization held"})}
	x.self = self
	x.names = names
	x.permBan = rt.None[string]()
}

// Self is `this` of the complete object. Code outside this file calls the overridable members through it
// (t.Self().CheckInternal(e)); calling them on the embedded TypeChecker is the `super` call.
func (x *TypeChecker) Self() TypeCheckerOverridable { return x.self }
func (x *TypeChecker) Names() *NameAnalyser { return x.names }
func (x *TypeChecker) CurMember() PScope    { return x.curMember }
func (x *TypeChecker) SetCurMember(v PScope) { x.curMember = v }
func (x *TypeChecker) CurFunction() *PFunction { return x.curFunction }
func (x *TypeChecker) SetCurFunction(v *PFunction) { x.curFunction = v }
func (x *TypeChecker) ResultAllowed() bool { return x.resultAllowed }
func (x *TypeChecker) SetResultAllowed(v bool) { x.resultAllowed = v }
func (x *TypeChecker) PermBan() rt.Option[string] {
    if x.sourceChecker!=nil{o,k:=sourceTypeCheckerFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker permBan"})};return sourcePDelimitedProjection(o.permBan)}
    return x.permBan
}
func (x *TypeChecker) SetPermBan(v rt.Option[string]) {
    if x.sourceChecker!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker unqualified permBan"})}
    x.permBan=v
}
func (x *TypeChecker) WarnAboutFunctionPermAmounts() bool { return x.warnAboutFunctionPermAmounts }
func (x *TypeChecker) SetWarnAboutFunctionPermAmounts(v bool) { x.warnAboutFunctionPermAmounts = v }
func (x *TypeChecker) Messages() []*FastMessage {
    if x.sourceChecker!=nil{o,k:=sourceTypeCheckerFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker messages"})};return o.messages.Values()}
    return x.messages
}
func (x *TypeChecker) SetMessages(v []*FastMessage) {
    if x.sourceChecker!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker native message projection"})}
    x.messages=v
}
func (*TypeChecker) ProductPrefix() string { return "TypeChecker" }
func (x *TypeChecker) ProductElements() []any { return []any{x.names} }

// Success is def success: Boolean = messages.isEmpty || messages.forall(m => !m.error).
func (x *TypeChecker) Success() bool {
    if x.sourceChecker!=nil{v,k:=sourceTypeCheckerSuccess(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker success"})};return v}
	return len(x.messages) == 0 || rt.Forall(x.messages, func(m *FastMessage) bool { return !m.Error() })
}

// Run is def run(p: PProgram, warnAboutFunctionPermAmounts: Boolean): Boolean.
func (x *TypeChecker) Run(p *PProgram, warnAboutFunctionPermAmounts bool) bool {
    if x.sourceChecker!=nil{
        result,known:=sourceTypeCheckerRun(x,p,warnAboutFunctionPermAmounts);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker.run"})}
        return result
    }
    x.warnAboutFunctionPermAmounts = warnAboutFunctionPermAmounts
	x.Check(p)
	return x.Success()
}

// Check is def check(p: PProgram): Unit.
func (x *TypeChecker) Check(p *PProgram) {
    if x.sourceChecker!=nil{
        if !sourceTypeCheckerCheckProgram(x,p){panic(SourceAnnotationInfoUnavailable{Stage:"actual source TypeChecker.check"})}
        return
    }
	/* [2022-03-14 Alessandro] Domain function declarations, method declarations and ordinary function declarations
	 * must be checked before their application is checked. Especially, this is because type variables in signatures
	 * must be resolved. However, the checks in the following block are independent of each other.
	 */
	for _, d := range p.Domains() {
		x.CheckFunctions(d)
	}
	for _, f := range p.Fields() {
		x.Check2(f)
	}
	for _, f := range p.Functions() {
		x.CheckDeclaration2(f)
	}
	for _, pr := range p.Predicates() {
		x.CheckDeclaration3(pr)
	}
	for _, m := range p.Methods() {
		x.CheckDeclaration(m)
	}
	/* [2022-03-14 Alessandro] Unfortunately, there is currently no mechanism of checking some extensions "signature" first
	 * and checking its "body" in a later step. However, there are currently no Extensions planned that would use this
	 * functionality. Hence we check all the extensions after declarations and signatures are checked. This allows
	 * extensions in which there are function, domain function and method applications.
	 */
	for _, e := range p.Extensions() {
		x.CheckExtension(e)
	}
	/* [2022-03-14 Alessandro]
	 * The following block of checks must occur after declarations and signatures are checked, but the checks in the block
	 * do not depend on each other. Note that extensions are checked beforehand, which allow function and method alike extensions.
	 */
	for _, d := range p.Domains() {
		x.CheckAxioms(d)
	}
	for _, f := range p.Functions() {
		x.CheckBody2(f)
	}
	for _, pr := range p.Predicates() {
		x.CheckBody3(pr)
	}
	for _, m := range p.Methods() {
		x.CheckBody(m)
	}
}

// CheckMember is def checkMember(m: PScope)(fcheck: => Unit): Unit.
func (x *TypeChecker) CheckMember(m PScope, fcheck func()) {
	oldCurMember := x.curMember
	x.curMember = m
	fcheck()
	x.curMember = oldCurMember
}

// CheckDeclaration is def checkDeclaration(m: PMethod): Unit.
func (x *TypeChecker) CheckDeclaration(m *PMethod) {
	x.CheckMember(m, func() {
		for _, a := range rt.Concat(rt.Up[PUnnamedTypedDeclaration](m.FormalArgs()), rt.Up[PUnnamedTypedDeclaration](m.FormalReturns())) {
			x.Check6(a.Typ())
		}
	})
}

// CheckBody is def checkBody(m: PMethod): Unit.
func (x *TypeChecker) CheckBody(m *PMethod) {
	x.CheckMember(m, func() {
		for _, p := range m.Pres().ToSeq() {
			x.Check7(p.E(), TypeHelper.Impure())
			x.CheckNoPermForpermExceptInhaleExhale(p.E(), false)
		}
		for _, p := range m.Posts().ToSeq() {
			x.Check7(p.E(), TypeHelper.Impure())
			x.CheckNoPermForpermExceptInhaleExhale(p.E(), false)
		}
		if m.Body().IsDefined() {
			x.Check5(rt.As[PStmt](m.Body().Get()))
		}
	})
}

// CheckDeclaration2 is def checkDeclaration(f: PFunction): Unit.
func (x *TypeChecker) CheckDeclaration2(f *PFunction) {
	x.CheckMember(f, func() {
		rt.Assert(x.curFunction == nil, nil)
		x.curFunction = f
		for _, a := range f.FormalArgs() {
			x.Check6(a.Typ())
		}
		x.Check6(f.Typ())
		x.curFunction = nil
	})
}

// CheckBody2 is def checkBody(f: PFunction): Unit.
func (x *TypeChecker) CheckBody2(f *PFunction) {
	x.CheckMember(f, func() {
		rt.Assert(x.curFunction == nil, nil)
		x.curFunction = f
		for _, p := range f.Pres().ToSeq() {
			x.Check7(p.E(), TypeHelper.Impure())
			x.CheckNoPermForpermExceptInhaleExhale(p.E(), false)
			x.CheckNoMagicWands(p.E())
		}
		x.permBan = rt.Some("function postconditions")
		x.resultAllowed = true
		for _, p := range f.Posts().ToSeq() {
			x.Check7(p.E(), TypeHelper.Bool())
			x.CheckNoPermForpermExceptInhaleExhale(p.E(), true)
		}
		x.permBan = rt.None[string]()
		if f.Body().IsDefined() {
			// result in the function body gets the error message somewhere else
			x.Check7(rt.As[*PBracedExp](f.Body().Get()).E().Inner(), f.Typ().(interface{ ResultType() PType }).ResultType())
		}
		x.resultAllowed = false
		x.curFunction = nil
	})
}

// CheckDeclaration3 is def checkDeclaration(p: PPredicate): Unit.
func (x *TypeChecker) CheckDeclaration3(p *PPredicate) {
	x.CheckMember(p, func() {
		for _, a := range p.FormalArgs() {
			x.Check6(a.Typ())
		}
	})
}

// CheckBody3 is def checkBody(p: PPredicate): Unit.
func (x *TypeChecker) CheckBody3(p *PPredicate) {
	x.CheckMember(p, func() {
		if p.Body().IsDefined() {
			b := rt.As[*PBracedExp](p.Body().Get())
			x.Check7(b.E().Inner(), TypeHelper.Impure())
			x.CheckNoMagicWands(b.E().Inner())
		}
	})
}

// Check2 is def check(f: PFields): Unit.
func (x *TypeChecker) Check2(f *PFields) {
	x.CheckMember(f, func() {
		for _, fd := range f.Fields().ToSeq() {
			fd.SetDecl(rt.Some(f))
			x.Check6(fd.Typ())
		}
	})
}

// CheckFunctions is def checkFunctions(d: PDomain): Unit.
func (x *TypeChecker) CheckFunctions(d *PDomain) {
	x.CheckMember(d, func() {
		for _, f := range d.Funcs() {
			x.Check4(f)
		}
	})
}

// CheckAxioms is def checkAxioms(d: PDomain): Unit.
func (x *TypeChecker) CheckAxioms(d *PDomain) {
	x.CheckMember(d, func() {
		for _, a := range d.Axioms() {
			x.Check3(a)
		}
	})
}

// Check3 is def check(a: PAxiom): Unit.
func (x *TypeChecker) Check3(a *PAxiom) {
	x.CheckMember(a, func() {
		x.Check7(a.Exp().E().Inner(), TypeHelper.Bool())
	})
}

// Check4 is def check(f: PDomainFunction): Unit.
func (x *TypeChecker) Check4(f *PDomainFunction) {
	x.Check6(f.Typ())
	for _, a := range f.FormalArgs() {
		x.Check6(a.Typ())
	}
	// This should probably be reported the name analyser instead
	idndefs := rt.FlatMap(f.DomainFunctionArgs().Inner().ToSeq(), func(a *PDomainFunctionArg) []*PIdnDef {
		if a.Name().IsDefined() {
			return []*PIdnDef{a.Name().Get()}
		}
		return nil
	})
	groups := rt.GroupBy(idndefs, func(d *PIdnDef) string { return d.Name() })
	for _, v := range groups.Values() {
		if len(v) > 1 {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(v[0], fmt.Sprintf("duplicate argument name `%s`", v[len(v)-1].Name()), true, true))
		}
	}
}

// Check5 is def check(stmt: PStmt): Unit.
func (x *TypeChecker) Check5(stmt PStmt) {
	switch s := stmt.(type) {
	case *PAnnotatedStmt:
		x.Check5(s.Stmt())
	case *PSeqn:
		x.CheckMember(s, func() {
			for _, st := range s.Ss().Inner().ToSeq() {
				x.Check5(st)
			}
		})
	case *PFold:
		x.AcceptNonAbstractPredicateAccess(s.E(), "abstract predicates cannot be folded")
		x.Check7(s.E(), TypeHelper.Predicate())
	case *PUnfold:
		x.AcceptNonAbstractPredicateAccess(s.E(), "abstract predicates cannot be unfolded")
		x.Check7(s.E(), TypeHelper.Predicate())
	case *PPackageWand:
		x.Check7(s.E(), TypeHelper.Wand())
		x.CheckMagicWand(s.E())
		if s.ProofScript().IsDefined() {
			x.Check5(s.ProofScript().Get())
		}
	case *PApplyWand:
		x.Check7(s.E(), TypeHelper.Wand())
		x.CheckMagicWand(s.E())
	case *PExhale:
		x.Check7(s.E(), TypeHelper.Impure())
	case *PAssert:
		x.Check7(s.E(), TypeHelper.Impure())
	case *PInhale:
		x.Check7(s.E(), TypeHelper.Impure())
	case *PAssume:
		x.Check7(s.E(), TypeHelper.Impure())
	case *PAssign:
		x.CheckAssign(s)
	case *PLabel:
		for _, i := range s.Invs().ToSeq() {
			x.Check7(i.E(), TypeHelper.Impure())
		}
	case *PGoto:
	case *PIf:
		x.Check7(s.Cond().Inner(), TypeHelper.Bool())
		x.Check5(s.Thn())
		if s.Els().IsDefined() {
			x.Check5(s.Els().Get())
		}
	case *PElse:
		x.Check5(s.Els())
	case *PWhile:
		x.Check7(s.Cond().Inner(), TypeHelper.Bool())
		for _, inv := range s.Invs().ToSeq() {
			x.Check7(inv.E(), TypeHelper.Impure())
			x.CheckNoPermForpermExceptInhaleExhale(inv.E(), false)
		}
		x.Check5(s.Body())
	case *PVars:
		for _, v := range s.Vars().ToSeq() {
			x.Check6(v.Typ())
		}
		if s.Assign().IsDefined() {
			x.CheckAssign(s.Assign().Get())
		}
	case *PDefine:
		/* Should have been removed right after parsing */
		panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected node %s found", rt.Str(stmt))))
	case *PQuasihavoc:
		var lhs rt.Option[PExp]
		if s.Lhs().IsDefined() {
			lhs = rt.Some(s.Lhs().Get().F1)
		}
		x.CheckHavoc(stmt, lhs, s.E())
	case *PQuasihavocall:
		for _, v := range s.Vars().ToSeq() {
			x.Check6(v.Typ())
		}
		// update the curMember, which contains quantified variable information
		oldCurMember := x.curMember
		x.curMember = s
		var lhs rt.Option[PExp]
		if s.Lhs().IsDefined() {
			lhs = rt.Some(s.Lhs().Get().F1)
		}
		// Actually type check the havoc
		x.CheckHavoc(stmt, lhs, s.E())
		// restore the previous curMember
		x.curMember = oldCurMember
	case PExtender:
		for _, message := range s.Typecheck(x, x.names).GetOrElse(func() []string { return nil }) {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(s, message, true, true))
		}
	case *PSkip:
	default:
		panic(rt.NewMatchError(stmt))
	}
}

// CheckAssign is def checkAssign(stmt: PAssign): Unit.
func (x *TypeChecker) CheckAssign(stmt *PAssign) {
	// Check targets
	for _, target := range stmt.Targets().ToSeq() {
		switch t := target.(type) {
		case *PIdnUseExp:
			idnref := t.Idnref()
			idnref.SetAssignUse(true)
			if len(idnref.Decls()) > 0 {
				idnref.FilterDecls(func(d PDeclarationInner) bool {
					_, ok := d.(PAssignableVarDecl)
					return ok
				})
				if idnref.Decl().IsDefined() {
					x.Check7(t, rt.As[PTypedVarDecl](idnref.Decl().Get()).Typ())
				} else if len(idnref.Decls()) == 0 {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("expected an assignable identifier `%s` as lhs", idnref.Name()), true, true))
				} else {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("ambiguous identifier `%s`, expected single parameter or local variable", idnref.Name()), true, true))
				}
			} else {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("undeclared identifier `%s`, expected parameter or local variable", idnref.Name()), true, true))
			}
		case *PFieldAccess:
			field := t.FieldIdnref()
			field.SetAssignUse(true)
			if field.Decl().IsDefined() {
				x.Check7(t, rt.As[*PFieldDecl](field.Decl().Get()).Typ())
			} else if len(field.Decls()) > 1 {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(field, fmt.Sprintf("ambiguous field `%s`", field.Name()), true, true))
			} else {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(field, fmt.Sprintf("undeclared field `%s`", field.Name()), true, true))
			}
		case *PCall:
			panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected node %s found", rt.Str(t))))
		default:
			panic(rt.NewMatchError(target))
		}
	}
	// Check rhs
	matched := false
	if c, ok := stmt.Rhs().(*PCall); ok {
		func_ := c.CallableIdnref()
		if stmt.Targets().Length() != 1 || rt.Forall(func_.Decls(), func(d PDeclarationInner) bool {
			_, isFn := d.(PAnyFunction)
			return !isFn
		}) {
			matched = true
			if func_.FilterDecls(func(d PDeclarationInner) bool {
				_, ok := d.(*PMethod)
				return ok
			}) {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(func_, fmt.Sprintf("undeclared call `%s`, expected function or method", func_.Name()), true, true))
			} else if func_.FilterDecls(func(d PDeclarationInner) bool {
				return len(d.(*PMethod).FormalArgs()) == len(c.Args())
			}) {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(c, "wrong number of arguments", true, true))
			} else if func_.FilterDecls(func(d PDeclarationInner) bool {
				return len(d.(*PMethod).FormalReturns()) == stmt.Targets().Length()
			}) {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, "wrong number of targets", true, true))
			} else if func_.Decl().IsEmpty() {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, "ambiguous method call", true, true))
			} else {
				m := rt.As[*PMethod](func_.Decl().Get())
				formalArgs := m.FormalArgs()
				formalTargets := m.FormalReturns()
				for _, fa := range formalArgs {
					x.Check6(fa.Typ())
				}
				pairs := rt.Concat(
					rt.Zip(rt.Up[PUnnamedTypedDeclaration](formalArgs), c.Args()),
					rt.Zip(rt.Up[PUnnamedTypedDeclaration](formalTargets), rt.Up[PExp](stmt.Targets().ToSeq())))
				for _, pair := range pairs {
					x.Check7(pair.F2, pair.F1.Typ())
				}
			}
		}
	}
	if !matched {
		if ne, ok := stmt.Rhs().(*PNewExp); ok && stmt.Targets().Length() == 1 {
			x.Check7(stmt.Targets().Head().(PExp), TypeHelper.Ref())
			if ne.Fields().Inner().IsRight() {
				for _, f := range ne.Fields().Inner().RightGet().ToSeq() {
					if len(f.Decls()) == 0 {
						x.messages = rt.Concat(x.messages, FastMessaging.Message(f, fmt.Sprintf("undeclared field `%s`", f.Name()), true, true))
					} else if len(f.Decls()) > 1 {
						x.messages = rt.Concat(x.messages, FastMessaging.Message(f, fmt.Sprintf("ambiguous field `%s`", f.Name()), true, true))
					}
				}
			}
		} else if stmt.Targets().Length() == 1 {
			x.Check7(stmt.Rhs(), stmt.Targets().Head().(PExp).Typ())
		} else if stmt.Op().IsEmpty() {
			// Anything after this has to satisfy `targets.length != 1 && !rhs.isInstanceOf[PCall]`:
			// Parsed `expr`
			x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, "invalid expression in statement position, only method calls with no returns are allowed in a statement position", true, true))
		} else if stmt.Targets().IsEmpty() {
			// Parsed `:= expr`
			x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, "expected a target when assigning an expression", true, true))
		} else {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, "expected a method call when assigning to multiple targets", true, true))
		}
	}
}

// CheckHavoc is def checkHavoc(stmt: PStmt, lhs: Option[PExp], e: PExp): Unit.
func (x *TypeChecker) CheckHavoc(stmt PStmt, lhs rt.Option[PExp], e PExp) {
	// If there is a condition, make sure that it is a Bool
	if lhs.IsDefined() {
		x.Check7(lhs.Get(), TypeHelper.Bool())
	}
	// Make sure that the rhs is a resource
	havocError := "Havoc statement must take a field access, predicate, or wand"
	switch pc := e.(type) {
	case *PFieldAccess:
		x.CheckTopTyped(e, rt.None[PType]())
	case *PCall:
		x.Check7(e, TypeHelper.Impure())
		// make sure that this is in fact a predicate
		if !pc.IsPredicate() {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, havocError, true, true))
		}
	case *PMagicWandExp:
		x.Check7(e, TypeHelper.Impure())
	default:
		x.messages = rt.Concat(x.messages, FastMessaging.Message(stmt, havocError, true, true))
	}
}

// AcceptNonAbstractPredicateAccess is def acceptNonAbstractPredicateAccess(exp: PExp, messageIfAbstractPredicate: String): Unit.
func (x *TypeChecker) AcceptNonAbstractPredicateAccess(exp PExp, messageIfAbstractPredicate string) {
	var call *PCall
	switch e := exp.(type) {
	case *PAccPred:
		if c, ok := e.Loc().(*PCall); ok {
			call = c
		}
	case *PCall:
		call = e
	}
	if call == nil {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(exp, "expected predicate access", true, true))
		return
	}
	if len(call.CallableIdnref().Decls()) == 0 {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(call.CallableIdnref(), fmt.Sprintf("undeclared predicate `%s`", call.CallableIdnref().Name()), true, true))
	} else if call.CallableIdnref().FilterDecls(func(d PDeclarationInner) bool {
		_, ok := d.(*PPredicate)
		return ok
	}) {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(call.CallableIdnref(), fmt.Sprintf("expected predicate access `%s", call.CallableIdnref().Name()), true, true))
	} else if call.CallableIdnref().Decl().IsEmpty() {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(call.CallableIdnref(), fmt.Sprintf("ambiguous predicate access `%s", call.CallableIdnref().Name()), true, true))
	} else if rt.As[*PPredicate](call.CallableIdnref().Decl().Get()).Body().IsEmpty() {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(call.CallableIdnref(), messageIfAbstractPredicate, true, true))
	}
}

// CheckMagicWand is def checkMagicWand(e: PExp): Unit.
func (x *TypeChecker) CheckMagicWand(e PExp) {
	if b, ok := e.(PBinExp); ok && b.Op().Rs() == WandObj {
		return
	}
	x.messages = rt.Concat(x.messages, FastMessaging.Message(e, "expected magic wand", true, true))
}

// CheckNoPermForpermExceptInhaleExhale is def checkNoPermForpermExceptInhaleExhale(e: PExp, skipForPerm: Boolean = false): Unit.
func (x *TypeChecker) CheckNoPermForpermExceptInhaleExhale(e PExp, skipForPerm bool) {
	errors := PNode_ShallowCollect(e, func(n PNode) (PExp, bool) {
		switch p := n.(type) {
		case *PCurPerm:
			return p, true
		case *PForPerm:
			if !skipForPerm {
				return p, true
			}
		case *PInhaleExhaleExp:
			return nil, true // match to prune traversal at the inhale-exhale node
		}
		return nil, false
	})
	for _, err := range errors {
		if err == nil {
			continue
		}
		x.messages = rt.Concat(x.messages, FastMessaging.Message(err, "preconditions, postconditions and invariants may only contain `perm` and `forperm` expressions inside of an inhale-exhale", true, true))
	}
}

// CheckNoMagicWands is def checkNoMagicWands(e: PExp): Unit.
func (x *TypeChecker) CheckNoMagicWands(e PExp) {
	for _, p := range PNode_ShallowCollect(e, func(n PNode) (*PMagicWandExp, bool) {
		w, ok := n.(*PMagicWandExp)
		return w, ok
	}) {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(p, "magic wands are not supported in function preconditions or predicates", true, true))
	}
}

// Check6 is def check(typ: PType): Unit.
func (x *TypeChecker) Check6(typ PType) {
	switch t := typ.(type) {
	case *PPrimitiv[*IntObjT]:
		/* Nothing to type check (or resolve) */
	case *PPrimitiv[*BoolObjT]:
	case *PPrimitiv[*PermObjT]:
	case *PPrimitiv[*RefObjT]:
	case *PPrimitiv[*RationalObjT]:
	case *PDomainType:
		if t.IsResolved() {
			/* Already resolved, nothing left to do */
			return
		}
		rt.Assert(!t.IsResolved(), func() string { return "Only yet-unresolved domain types should be type-checked and resolved" })
		domain := t.Domain()
		args := t.Args()
		if args.IsDefined() {
			for _, a := range args.Get().Inner().ToSeq() {
				x.Check6(a)
			}
		}
		t.SetKind(Undeclared)
		if len(domain.Decls()) == 0 {
			if args.IsDefined() {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("undeclared type `%s`, expected domain", domain.Name()), true, true))
			} else {
				x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("undeclared type `%s`", domain.Name()), true, true))
			}
		} else {
			if args.IsDefined() {
				if domain.FilterDecls(func(d PDeclarationInner) bool {
					dom, ok := d.(*PDomain)
					return ok && dom.TypVars().IsDefined() && dom.TypVars().Get().Inner().Length() == args.Get().Inner().Length()
				}) {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("undeclared type `%s`, expected domain with %d type argument%s", domain.Name(), args.Get().Inner().Length(), map[bool]string{true: "", false: "s"}[args.Get().Inner().Length() == 1]), true, true))
				}
			} else {
				if domain.FilterDecls(func(d PDeclarationInner) bool {
					dom, ok := d.(*PDomain)
					return !ok || dom.TypVars().IsEmpty()
				}) {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("undeclared type `%s`, found domain with type arguments", domain.Name()), true, true))
				}
			}
			if domain.Decl().IsEmpty() {
				if len(domain.Decls()) > 1 {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(t, fmt.Sprintf("ambiguous type `%s`", domain.Name()), true, true))
				}
			} else {
				switch d := domain.Decl().Get().(type) {
				case *PDomain:
					// Should never fail, checked above with `filterDecls`
					var argsLen rt.Option[int]
					if args.IsDefined() {
						argsLen = rt.Some(args.Get().Inner().Length())
					}
					var typVarsLen rt.Option[int]
					if d.TypVars().IsDefined() {
						typVarsLen = rt.Some(d.TypVars().Get().Inner().Length())
					}
					x.Ensure(rt.Equal(argsLen, typVarsLen), typ, "wrong number of type arguments")
					t.SetKind(DomainObj)
				case *PTypeVarDecl:
					t.SetKind(TypeVarObj)
				default:
					panic(rt.NewMatchError(d))
				}
			}
		}
	case *PSeqType:
		x.Check6(t.ElementType().Inner())
	case *PSetType:
		x.Check6(t.ElementType().Inner())
	case *PMultisetType:
		x.Check6(t.ElementType().Inner())
	case *PMapType:
		x.Check6(t.KeyType())
		x.Check6(t.ValueType())
	case *PFunctionType:
		for _, a := range t.ArgTypes() {
			x.Check6(a)
		}
		x.Check6(t.ResultType())
	case PExtender:
		for _, message := range t.Typecheck(x, x.names).GetOrElse(func() []string { return nil }) {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(t, message, true, true))
		}
	case PInternalType:
		panic(rt.NewRuntimeException("unexpected use of internal typ"))
	default:
		panic(rt.NewMatchError(typ))
	}
}

// UnifySequenceWithSubstitutions is def unifySequenceWithSubstitutions(rlts, argData): Either[(PType, PType, PExp), Seq[PTypeSubstitution]].
//
// Parameters:
// rlts: local substitutions, refreshed
// argData: a sequence of tuples, one per op arguments, where
//	_1 is the type of the argument expression
//	_2 is the fresh local argument type
//	_3 is the set of substitutions of the argument expression
//	_4 is the argument expression itself (used to extract a precise position)
// Returns:
// Either a new type substitution (right case) or, in case of failure (left) a triple containing
//	_1 the expected type
//	_2 the found type
//	_3 the argument that caused the failure
func (x *TypeChecker) UnifySequenceWithSubstitutions(rlts []PTypeSubstitution, argData []rt.Tuple4[PType, PType, []PTypeSubstitution, PExp]) rt.Either[rt.Tuple3[PType, PType, PExp], []PTypeSubstitution] {
	isLeft := func(e rt.Either[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal]) bool { return e.IsLeft() }
	toOption := func(e rt.Either[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal]) []*PTypeSubstitutionInternal {
		if e.IsRight() {
			return []*PTypeSubstitutionInternal{e.RightGet()}
		}
		return nil
	}
	// Merge all the substitutions of all arguments
	pss := rt.Map1(rlts, func(ts PTypeSubstitution) *PTypeSubstitutionInternal {
		return NewPTypeSubstitutionInternal(PTypeSubstitutionObj.Apply(ts.M()), NewPTypeSubstitution(rt.EmptyMap[string, PType](), true))
	})
	for _, tri := range argData {
		var current []rt.Either[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal]
		for _, ps := range pss {
			for _, aps := range tri.F3 {
				current = append(current, ps.Compose(aps))
			}
		}
		allBad := rt.Forall(current, isLeft)
		if allBad {
			badMatch := rt.Find(current, isLeft)
			badTypes := badMatch.Get().LeftGet()
			return rt.Left[rt.Tuple3[PType, PType, PExp], []PTypeSubstitution](rt.T3(badTypes.F1, badTypes.F2, tri.F4))
		}
		pss = rt.FlatMap(current, toOption)
	}

	// Add in the signature -> argument type substitutions
	for _, tri := range argData {
		var current []rt.Either[rt.Tuple2[PType, PType], *PTypeSubstitutionInternal]
		for _, ps := range pss {
			current = append(current, ps.Add(tri.F1, tri.F2, ps).Map(func(v any) *PTypeSubstitutionInternal {
				return rt.As[*PTypeSubstitutionInternal](v)
			}))
		}
		allBad := rt.Forall(current, isLeft)
		if allBad {
			badMatch := rt.Find(current, isLeft)
			badTypes := badMatch.Get().LeftGet()
			return rt.Left[rt.Tuple3[PType, PType, PExp], []PTypeSubstitution](rt.T3(badTypes.F1, badTypes.F2, tri.F4))
		}
		pss = rt.FlatMap(current, toOption)
	}
	return rt.Right[rt.Tuple3[PType, PType, PExp]](rt.Map1(pss, func(ps *PTypeSubstitutionInternal) PTypeSubstitution { return ps.Collapse() }))
}

// Ground is def ground(exp: PExp, pts: PTypeSubstitution): PTypeSubstitution.
func (x *TypeChecker) Ground(exp PExp, pts PTypeSubstitution) PTypeSubstitution {
	// Map.flatMap yields a sequence, so a variable that is free in several types occurs several times.
	freeVars := rt.FlatMap(pts.M().Entries(), func(kv rt.Tuple2[string, PType]) []string {
		return kv.F2.FreeTypeVariables().Diff(pts.M().KeySet()).ToSeq()
	})
	ts := pts
	for _, fv := range freeVars {
		var chosenType PType = PTypeSubstitutionObj.DefaultType()
		if domain, ok := PNode_GetAncestor[*PDomain](x.curMember).Unpack(); ok {
			// If we are inside the domain that defines the type variable, then we choose the type variable itself
			// as the default.
			// The name pf domain function application type variables has the form
			// domainName + PTypeVar.domainNameSep + typeVarName + PTypeVar.sep + index
			if strings.HasPrefix(fv, domain.Idndef().Name()+PTypeVar.DomainNameSep()) {
				tvName := fv[len(domain.Idndef().Name())+1:]
				if strings.Contains(tvName, PTypeVar.Sep()) {
					tvName = tvName[:strings.Index(tvName, PTypeVar.Sep())]
					if rt.Exists(domain.TypVarsSeq(), func(tv *PTypeVarDecl) bool { return tv.Idndef().Name() == tvName }) {
						// The type variable refers to an actual type variable of the current domain.
						chosenType = PTypeVar.Apply(tvName)
					}
				}
			}
		}
		if rt.Equal(chosenType, PTypeSubstitutionObj.DefaultType()) {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(exp, fmt.Sprintf("unconstrained type parameter, substituting default type %s", rt.Str(PTypeSubstitutionObj.DefaultType())), true, false))
		}
		ts = pTypeSubstitutionResult(ts.Add(PTypeVar.Apply(fv), chosenType, ts)).RightGet()
	}
	return ts
}

// SelectAndGroundTypeSubstitution is def selectAndGroundTypeSubstitution(exp: PExp, etss: Seq[PTypeSubstitution]): PTypeSubstitution.
func (x *TypeChecker) SelectAndGroundTypeSubstitution(exp PExp, etss []PTypeSubstitution) PTypeSubstitution {
	rt.Require(len(etss) > 0, nil)
	return x.Ground(exp, etss[0])
}

// TypeError is def typeError(exp: PExp).
func (x *TypeChecker) TypeError(exp PExp) {
	x.messages = rt.Concat(x.messages, FastMessaging.Message(exp, "type error", true, true))
}

// Check7 is def check(exp: PExp, expected: PType).
func (x *TypeChecker) Check7(exp PExp, expected PType) {
	if t, ok := exp.(PExtender); ok {
		for _, message := range t.Typecheck2(x, x.names, expected).GetOrElse(func() []string { return nil }) {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(exp, message, true, true))
		}
		return
	}
	x.CheckTopTyped(exp, rt.Some(expected))
}

// CheckTopTyped is def checkTopTyped(exp: PExp, oexpected: Option[PType]): Unit.
func (x *TypeChecker) CheckTopTyped(exp PExp, oexpected rt.Option[PType]) {
	x.self.CheckInternal(exp)
	if exp.Typ().IsValidOrUndeclared() && len(exp.TypeSubstitutions()) > 0 {
		var etss []PTypeSubstitution
		if oexpected.IsDefined() && oexpected.Get().IsValidOrUndeclared() {
			etss = rt.FlatMap(exp.TypeSubstitutions(), func(ts PTypeSubstitution) []PTypeSubstitution {
				if added := pTypeSubstitutionResult(ts.Add(exp.Typ(), oexpected.Get(), ts)); added.IsRight() {
					return []PTypeSubstitution{added.RightGet()}
				}
				return nil
			})
		} else {
			etss = exp.TypeSubstitutions()
		}
		error := true
		if len(etss) > 0 {
			ts := x.SelectAndGroundTypeSubstitution(exp, etss)
			exp.ForceSubstitution(ts)
			error = oexpected.IsDefined() && !TypeHelper.IsSubtype(exp.Typ(), oexpected.Get())
		}
		if error {
			if oexpected.IsDefined() {
				expected := oexpected.Get()
				var reportedActual PType
				if exp.Typ().IsGround() {
					reportedActual = exp.Typ()
				} else {
					reportedActual = exp.Typ().Substitute(x.SelectAndGroundTypeSubstitution(exp, exp.TypeSubstitutions()))
				}
				x.messages = rt.Concat(x.messages, FastMessaging.Message(exp, fmt.Sprintf("found incompatible type `%s`, expected `%s`", reportedActual.Pretty(rt.EmptyPF[PNode, string]()), expected.Pretty(rt.EmptyPF[PNode, string]())), true, true))
			} else {
				x.TypeError(exp)
			}
		}
	}
}

// CheckInternal is def checkInternal(exp: PExp): Unit.
func (x *TypeChecker) CheckInternal(exp PExp) {
	// Set the type of 'exp', and check that the actual type is allowed by one of the expected types.
	setType := func(actual PType) { exp.SetTyp(actual) }
	// Sets an error type for 'exp' to suppress further warnings.
	setErrorType := func() { setType(NewPUnknown()) }
	// Issue an error for the node at 'n'. Also sets an error type for 'exp' to suppress
	// further warnings.
	//
	// TODO: Similar to Consistency.recordIfNot. Combine!
	issueError := func(n PNode, m string) {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(n, m, true, true))
		setErrorType() // suppress further warnings
	}
	// Checks if a given expression contains a permission amount that is more specific than stating whether an amount is zero or positive.
	var hasSpecificPermAmounts func(e PExp) bool
	hasSpecificPermAmounts = func(e PExp) bool {
		switch v := e.(type) {
		case *PCondExp:
			return hasSpecificPermAmounts(v.Thn()) || hasSpecificPermAmounts(v.Els())
		case *PWildcard:
			return false
		case *PNoPerm:
			return false
		default:
			return true
		}
	}
	getFreshTypeSubstitution := func(tvs []*PDomainType) *PTypeRenaming {
		return PTypeVar.FreshTypeSubstitutionPTVs(tvs)
	}
	// Checks that a substitution is fully reduced (idempotent)
	refreshWith := func(ts PTypeSubstitution, rts *PTypeRenaming) PTypeSubstitution {
		rt.Require(ts.IsFullyReduced(), nil)
		rt.Require(rts.IsFullyReduced(), nil)
		//      require(rts.values.forall { case pdt: PDomainType if pdt.isTypeVar => true case _ => false })
		return PTypeSubstitutionObj.This(PTypeSubstitution_Map(ts, func(kv rt.Tuple2[string, PType]) rt.Tuple2[string, PType] {
			return rt.T2(rts.Rename(kv.F1), kv.F2.Substitute(rts))
		}))
	}
	var extraReturnTypeConstraint rt.Option[PType]

	switch e := exp.(type) {
	/*
	   An extra hook for extending the TypeChecker in case of expressions as this portion of the TypeChecker for expressions is
	   accessible only when an expression is used inside another expression(an extremely frequent occurrence).
	   The main aim is to give the plugin developer more options as to whether type checking with an expected return type
	   is preferred or a simplistic approach.
	*/
	case PExtender:
		for _, message := range e.Typecheck(x, x.names).GetOrElse(func() []string { return nil }) {
			x.messages = rt.Concat(x.messages, FastMessaging.Message(exp, message, true, true))
		}
	case *PAnnotatedExp:
		x.self.CheckInternal(e.E())
		setType(e.E().Typ())
	case *PResultLit:
		if x.resultAllowed {
			setType(x.curFunction.Typ().(interface{ ResultType() PType }).ResultType())
		} else {
			issueError(e, "`result` can only be used in function postconditions")
		}
	case PSimpleLiteral:
	case POpApp:
		poa := e
		if len(poa.TypeSubstitutions()) == 0 {
			for _, a := range poa.Args() {
				x.self.CheckInternal(a)
			}
			nestedTypeError := !rt.Forall(poa.Args(), func(a PExp) bool { return a.Typ().IsValidOrUndeclared() })
			if !nestedTypeError {
				// Check purity of arguments
				for _, a := range poa.RequirePure() {
					if !a.Typ().IsPure() {
						issueError(a, "argument is not pure")
					}
				}
				switch p := poa.(type) {
				case *PCall:
					explicitType := p.TypeAnnotated()
					if explicitType.IsDefined() {
						t := explicitType.Get().F2
						x.Check6(t)
						if !t.IsValidOrUndeclared() {
							nestedTypeError = true
						}
					}
					func_ := p.CallableIdnref()
					// Resolve the function name to a function declaration
					if len(func_.Decls()) > 0 {
						func_.FilterDecls(func(d PDeclarationInner) bool {
							_, ok := d.(PAnyFunction)
							return ok
						})
						if len(func_.Decls()) == 0 {
							issueError(func_, "expected function or predicate")
						} else if len(func_.Decls()) > 1 {
							issueError(func_, "ambiguous function or predicate")
						}
					}
					if len(func_.Decls()) == 0 {
						issueError(func_, fmt.Sprintf("undeclared call `%s`, expected function or predicate", func_.Name()))
					} else if func_.FilterDecls(func(d PDeclarationInner) bool {
						_, ok := d.(PAnyFunction)
						return ok
					}) {
						issueError(func_, fmt.Sprintf("invalid method call `%s` in expression position, expected function or predicate", func_.Name()))
					} else if func_.Decl().IsEmpty() {
						issueError(func_, fmt.Sprintf("ambiguous call `%s`", func_.Name()))
					} else {
						fd := rt.As[PAnyFunction](func_.Decl().Get())
						x.Ensure(len(fd.FormalArgs()) == len(p.Args()), p, "wrong number of arguments")
						if !nestedTypeError {
							if explicitType.IsDefined() {
								extraReturnTypeConstraint = rt.Some(explicitType.Get().F2)
							}
							switch pf := fd.(type) {
							case *PFunction:
								x.CheckMember(fd, func() {
									x.Check6(fd.Typ())
									for _, a := range fd.FormalArgs() {
										x.Check6(a.Typ())
									}
								})
								if PNode_IsDescendant[*PAxiom](p) && rt.Exists(pf.Pres().ToSeq(), func(pre *PSpecification) bool { return pre.K().Rs() == Requires }) {
									// A domain axiom, which must always be well-defined, is calling a function that has at least
									// one real precondition (i.e., not just a requires clause or something similar that's
									// temporarily represented as a precondition), which means that the call may not always be
									// well-defined. This is not allowed.
									issueError(func_, fmt.Sprintf("Cannot use function %s, which has preconditions, inside axiom", func_.Name()))
								}
							case *PDomainFunction:
								domain := pf.Domain()
								typVars := domain.TypVarsSeq()
								fdtv := PTypeVar.FreshTypeSubstitution(rt.Distinct(rt.Map1(typVars, func(tv *PTypeVarDecl) string { return tv.Idndef().Name() })), rt.Some(domain.Idndef().Name())) //fresh domain type variables
								p.SetDomainTypeRenaming(rt.Some(fdtv))
								p.SetExtraLocalTypeVariables_(rt.SetFromSeq(rt.Map1(typVars, func(tv *PTypeVarDecl) *PDomainType { return PTypeVar.Apply(tv.Idndef().Name()) })))
							case *PPredicate:
								if explicitType.IsDefined() {
									issueError(p, "predicate call cannot have an explicit type")
								}
							default:
								panic(rt.NewMatchError(fd))
							}
						}
					}
				case *PUnfolding:
					x.AcceptNonAbstractPredicateAccess(p.Acc(), "abstract predicates cannot be unfolded")
				case *PApplying:
					x.CheckMagicWand(p.Wand())
				// We checked that the `rcv` is valid above with `poa.args.foreach(checkInternal)`
				case *PFieldAccess:
					idnref := p.FieldIdnref()
					if len(idnref.Decls()) == 0 {
						issueError(idnref, fmt.Sprintf("undeclared field `%s`", idnref.Name()))
					} else if idnref.Decl().IsEmpty() {
						issueError(idnref, fmt.Sprintf("ambiguous field `%s`", idnref.Name()))
					}
				case *PAccPred:
					switch loc := p.Loc().(type) {
					case *PFieldAccess:
					case *PCall:
						if !loc.IsPredicate() {
							issueError(loc, "specified location is not a field nor a predicate")
						}
					default:
						issueError(loc, "specified location is not a field nor a predicate")
					}
					if p.PermExp().IsDefined() {
						if _, isFunc := x.curMember.(*PFunction); isFunc && x.warnAboutFunctionPermAmounts && hasSpecificPermAmounts(p.PermExp().Get()) {
							msg := "Function contains specific permission amount that will be treated like wildcard if it is positive and none otherwise."
							x.messages = rt.Concat(x.messages, FastMessaging.Message(p.PermExp().Get(), msg, true, false))
						}
					}
				case PEmptyCollectionLiteral:
					if !p.PElementType().IsValidOrUndeclared() {
						x.Check6(p.PElementType())
					}
				case *PEmptyMap:
					if !p.PKeyType().IsValidOrUndeclared() || !p.PValueType().IsValidOrUndeclared() {
						if !p.PKeyType().IsValidOrUndeclared() {
							x.Check6(p.PKeyType())
						}
						if !p.PValueType().IsValidOrUndeclared() {
							x.Check6(p.PValueType())
						}
					}
				case *PCurPerm:
					if x.permBan.IsDefined() {
						issueError(poa, fmt.Sprintf("%s are not allowed to contain `perm` expressions", x.permBan.Get()))
					}
				}
			}
			if len(poa.Signatures()) > 0 && rt.Forall(poa.Args(), func(a PExp) bool { return len(a.TypeSubstitutions()) > 0 }) && !nestedTypeError {
				ltr := getFreshTypeSubstitution(rt.ToSeq(poa.LocalScope())) //local type renaming - fresh versions
				rlts := rt.Map1(poa.Signatures(), func(ts PTypeSubstitution) PTypeSubstitution { return refreshWith(ts, ltr) }) //local substitutions refreshed
				rrt := rt.As[*PDomainType](POpAppObj.PRes().Substitute(ltr)) // return type (which is a dummy type variable) replaced with fresh type
				// Continue only if there was no error in the arguments
				if len(rlts) > 0 && rt.Forall(poa.Args(), func(a PExp) bool { return len(a.TypeSubstitutions()) > 0 }) && !nestedTypeError {
					flat := rt.Map1(rt.Indices(poa.Args()), func(i int) PType { return POpAppObj.PArg(i).Substitute(ltr) }) //fresh local argument types
					// the quadruples below are: (fresh argument type, argument type as used in domain of substitutions, substitutions, expression)
					argData := rt.Map1(rt.Indices(flat), func(i int) rt.Tuple4[PType, PType, []PTypeSubstitution, PExp] {
						return rt.T4[PType, PType, []PTypeSubstitution, PExp](poa.Args()[i].Typ(), flat[i], poa.Args()[i].TypeSubsDistinct(), poa.Args()[i])
					})
					if extraReturnTypeConstraint.IsDefined() {
						argData = append(argData, rt.T4[PType, PType, []PTypeSubstitution, PExp](extraReturnTypeConstraint.Get(), rrt, []PTypeSubstitution{PTypeSubstitutionObj.Id()}, exp))
					}
					unifiedSequence := x.UnifySequenceWithSubstitutions(rlts, argData)
					if unifiedSequence.IsLeft() && len(poa.TypeSubstitutions()) == 0 {
						problem := unifiedSequence.LeftGet()
						x.messages = rt.Concat(x.messages, FastMessaging.Message(problem.F3, fmt.Sprintf("found incompatible type `%s`, expected `%s`", problem.F1.Pretty(rt.EmptyPF[PNode, string]()), problem.F2.Pretty(rt.EmptyPF[PNode, string]())), true, true))
					} else {
						pOpAppTypeSubstitutions(poa).Append(unifiedSequence.RightGet()...)
						ts := poa.TypeSubsDistinct()
						if len(ts) == 1 {
							poa.SetTyp(rrt.Substitute(ts[0]))
						} else {
							poa.SetTyp(rrt)
						}
					}
				} else {
					pOpAppTypeSubstitutions(poa).Clear()
					// Try to get a correct type even though the
					ts := rt.Distinct(rt.Map1(rlts, func(ts PTypeSubstitution) PType { return rrt.Substitute(ts) }))
					if len(ts) == 1 {
						pOpAppTypeSubstitutions(poa).Append(rt.Find(rlts, func(ts PTypeSubstitution) bool { return ts.Contains(rrt) }).Get())
						poa.SetTyp(ts[0])
					} else {
						poa.SetTyp(NewPUnknown())
					}
				}
			}
		}
	case *PIdnUseExp:
		idnref := e.Idnref()
		if len(idnref.Decls()) == 0 {
			issueError(e, fmt.Sprintf("undeclared identifier `%s`", idnref.Name()))
		} else if idnref.Decl().IsEmpty() {
			issueError(e, fmt.Sprintf("ambiguous identifier `%s`", idnref.Name()))
		} else {
			e.SetTyp(rt.As[PTypedVarDecl](idnref.Decl().Get()).Typ())
		}
	case *PVersionedIdnUseExp:
		if len(e.Decls()) == 0 {
			issueError(e, fmt.Sprintf("undeclared identifier `%s`", e.Name()))
		} else if e.Decl().IsEmpty() {
			issueError(e, fmt.Sprintf("ambiguous identifier `%s`", e.Name()))
		} else {
			e.SetTyp(rt.As[PTypedVarDecl](e.Decl().Get()).Typ())
		}
	case *PLet:
		oldCurMember := x.curMember
		x.curMember = e
		x.self.CheckInternal(e.Exp().Inner())
		x.self.CheckInternal(e.NestedScope().Body())
		e.SetTyp(e.NestedScope().Body().Typ())
		x.curMember = oldCurMember
	case *PForPerm:
		if x.permBan.IsDefined() {
			issueError(e, fmt.Sprintf("%s are not allowed to contain `forperm` expressions", x.permBan.Get()))
		}
		oldCurMember := x.curMember
		x.curMember = e
		for _, v := range e.BoundVars() {
			x.Check6(v.Typ())
		}
		oldPermBan := x.permBan
		x.permBan = rt.Some("forperm quantifier bodies")
		x.Check7(e.Body(), TypeHelper.Bool())
		x.permBan = oldPermBan
		x.CheckTopTyped(e.AccessRes(), rt.None[PType]())
		for _, trg := range e.Triggers() {
			for _, tpe := range trg.Exp().Inner().ToSeq() {
				x.CheckTopTyped(tpe, rt.None[PType]())
			}
		}
		e.SetTypeSubstitutions_(rt.Distinct(e.Body().TypeSubstitutions()))
		e.SetTyp(TypeHelper.Bool())
		x.curMember = oldCurMember
	case PQuantifier:
		oldCurMember := x.curMember
		x.curMember = e
		for _, v := range e.BoundVars() {
			x.Check6(v.Typ())
		}
		var expected PType = TypeHelper.Bool()
		if _, isForall := e.(*PForall); isForall {
			expected = TypeHelper.Impure()
		}
		x.Check7(e.Body(), expected)
		for _, trg := range e.Triggers() {
			for _, tpe := range trg.Exp().Inner().ToSeq() {
				x.CheckTopTyped(tpe, rt.None[PType]())
			}
		}
		e.SetTypeSubstitutions_(rt.Distinct(e.Body().TypeSubstitutions()))
		e.SetTyp(e.Body().Typ())
		x.curMember = oldCurMember
	case *PNewExp:
		issueError(e, "unexpected use of `new` as an expression")
	default:
		panic(rt.NewMatchError(exp))
	}
}

// typeSubstitutionsDeque is the mutable `_typeSubstitutions` that the final `typeSubstitutions` of POpApp returns
// upstream. POpApp.TypeSubstitutions is a snapshot, so the type checker updates the deque through this accessor.
func (m *POpAppMixin) typeSubstitutionsDeque() *rt.Buffer[PTypeSubstitution] {
    if m.sourceOp!=nil{m.sourceOp.invalid=true} // native mutable projection exposure
	return m.typeSubstitutions_
}

// pOpAppTypeSubstitutions is `poa.typeSubstitutions` as the target of `++=`, `+=` and `clear()`.
func pOpAppTypeSubstitutions(poa POpApp) *rt.Buffer[PTypeSubstitution] {
	return poa.(interface {
		typeSubstitutionsDeque() *rt.Buffer[PTypeSubstitution]
	}).typeSubstitutionsDeque()
}

// CheckExtension is def checkExtension(e: PExtender): Unit.
func (x *TypeChecker) CheckExtension(e PExtender) {
	for _, message := range e.Typecheck(x, x.names).GetOrElse(func() []string { return nil }) {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(e, message, true, true))
	}
}

// Ensure is def ensure(b: Boolean, node: PNode, msg: String): Unit.
// If b is false, report an error for node.
func (x *TypeChecker) Ensure(b bool, node PNode, msg string) {
	if !b {
		x.messages = rt.Concat(x.messages, FastMessaging.Message(node, msg, true, true))
	}
}

// DeclarationMap is the case class DeclarationMap(decls = HashMap.empty, unique = HashMap.empty, refs = HashMap.empty,
// isMember, isGlobal = false). The defaults are passed explicitly at every call site.
type DeclarationMap struct {
	decls    *rt.MutMap[string, *rt.Buffer[PDeclaration]]
	unique   *rt.MutMap[string, rt.Tuple2[bool, PDeclaration]]
	refs     *rt.MutMap[string, *rt.Buffer[PIdnUseName]]
	isMember bool
	isGlobal bool
}

func NewDeclarationMap(decls *rt.MutMap[string, *rt.Buffer[PDeclaration]], unique *rt.MutMap[string, rt.Tuple2[bool, PDeclaration]], refs *rt.MutMap[string, *rt.Buffer[PIdnUseName]], isMember bool, isGlobal bool) *DeclarationMap {
	return &DeclarationMap{decls: decls, unique: unique, refs: refs, isMember: isMember, isGlobal: isGlobal}
}

// newEmptyDeclarationMap is DeclarationMap(isMember = .., isGlobal = ..): decls, unique and refs are mutable.HashMap.empty.
func newEmptyDeclarationMap(isMember bool, isGlobal bool) *DeclarationMap {
	return NewDeclarationMap(rt.NewMutMap[string, *rt.Buffer[PDeclaration]](), rt.NewMutMap[string, rt.Tuple2[bool, PDeclaration]](), rt.NewMutMap[string, *rt.Buffer[PIdnUseName]](), isMember, isGlobal)
}
func (x *DeclarationMap) Decls() *rt.MutMap[string, *rt.Buffer[PDeclaration]] { return x.decls }
func (x *DeclarationMap) Unique() *rt.MutMap[string, rt.Tuple2[bool, PDeclaration]] { return x.unique }
func (x *DeclarationMap) Refs() *rt.MutMap[string, *rt.Buffer[PIdnUseName]] { return x.refs }
func (x *DeclarationMap) IsMember() bool { return x.isMember }
func (x *DeclarationMap) IsGlobal() bool { return x.isGlobal }
func (*DeclarationMap) ProductPrefix() string { return "DeclarationMap" }
func (x *DeclarationMap) ProductElements() []any {
	return []any{x.decls, x.unique, x.refs, x.isMember, x.isGlobal}
}

// CheckUnique is def checkUnique(decl: PDeclaration, canUnique: Boolean): Option[PDeclaration].
func (x *DeclarationMap) CheckUnique(decl PDeclaration, canUnique bool) rt.Option[PDeclaration] {
	name := decl.Idndef().Name()
	uniq := x.unique.Get(name)
	uniqGlobal := uniq.IsDefined() && uniq.Get().F1 && func() bool { _, ok := uniq.Get().F2.(PGlobalUniqueDeclaration); return ok }()
	uniqMember := uniqGlobal || (uniq.IsDefined() && uniq.Get().F1 && func() bool { _, ok := uniq.Get().F2.(PMemberUniqueDeclaration); return ok }())
	uniqScope := uniqMember || (uniq.IsDefined() && uniq.Get().F1 && func() bool { _, ok := uniq.Get().F2.(PScopeUniqueDeclaration); return ok }())
	switch decl.(type) {
	case PGlobalUniqueDeclaration:
		if canUnique {
			x.unique.Put(name, rt.T2[bool, PDeclaration](canUnique, decl))
			return declarationMapUniqueValue(uniq)
		}
	case PMemberUniqueDeclaration:
		if !uniqGlobal && canUnique {
			x.unique.Put(name, rt.T2[bool, PDeclaration](canUnique, decl))
			return declarationMapUniqueValue(uniq)
		}
	case PScopeUniqueDeclaration:
		if !uniqMember && canUnique {
			x.unique.Put(name, rt.T2[bool, PDeclaration](canUnique, decl))
			return declarationMapUniqueValue(uniq)
		}
	}
	if uniqScope {
		return declarationMapUniqueValue(uniq)
	}
	// Neither is unique, use last seen
	x.unique.Put(name, rt.T2[bool, PDeclaration](canUnique, decl))
	return rt.None[PDeclaration]()
}

// declarationMapUniqueValue is uniq.map(_._2).
func declarationMapUniqueValue(uniq rt.Option[rt.Tuple2[bool, PDeclaration]]) rt.Option[PDeclaration] {
	if uniq.IsDefined() {
		return rt.Some(uniq.Get().F2)
	}
	return rt.None[PDeclaration]()
}

// NewDecl is def newDecl(decl: PDeclaration).
func (x *DeclarationMap) NewDecl(decl PDeclaration) {
	name := decl.Idndef().Name()
	// Backward references
	if _, ok := decl.(PBackwardDeclaration); ok {
		if rs, ok2 := x.refs.Lookup(name); ok2 {
			for _, r := range rs.ToSeq() {
				r.NewDecl(decl)
			}
		}
	}
	// Add to declaration map
	buf := x.decls.GetOrElseUpdate(name, func() *rt.Buffer[PDeclaration] { return rt.NewBuffer[PDeclaration]() })
	if _, ok := decl.(POverridesDeclaration); ok {
		buf.Clear()
	}
	buf.Append(decl)
}

// Merge is def merge(map: DeclarationMap): Seq[(PDeclaration, PDeclaration)].
func (x *DeclarationMap) Merge(map_ *DeclarationMap) []rt.Tuple2[PDeclaration, PDeclaration] {
	// Add outer decls to inner refs
	for _, r := range map_.refs.Entries() {
		if ds, ok := x.decls.Lookup(r.F1); ok {
			for _, ref := range r.F2.ToSeq() {
				if rt.Forall(ref.Decls(), func(d PDeclarationInner) bool {
					_, isOverride := d.(POverridesDeclaration)
					return !isOverride
				}) {
					ref.PrependDecls(rt.Up[PDeclarationInner](ds.ToSeq()))
				}
			}
		}
	}
	// Save inner decls and add them to outer refs
	for _, buf := range map_.decls.Values() {
		for _, d := range buf.ToSeq() {
			_, isLocal := d.(PLocalDeclaration)
			_, isMemberDecl := d.(PMemberDeclaration)
			_, isGlobalDecl := d.(PGlobalDeclaration)
			if !isLocal && !(isMemberDecl && map_.isMember) && !(isGlobalDecl && map_.isGlobal) {
				x.NewDecl(d)
			}
		}
	}
	// Save inner refs
	for _, r := range map_.refs.Entries() {
		x.refs.GetOrElseUpdate(r.F1, func() *rt.Buffer[PIdnUseName] { return rt.NewBuffer[PIdnUseName]() }).Append(r.F2.ToSeq()...)
	}
	// Propagate inner unique declarations to outer.
	// Cannot simply use `decls` since we could miss an inner local declaration clashing with an outer unique one (or even a `PLocalDeclaration` which is `PGlobalUniqueDeclaration`)
	var out []rt.Tuple2[PDeclaration, PDeclaration]
	for _, u := range map_.unique.Values() {
		inScope, d := u.F1, u.F2
		_, isGlobalUnique := d.(PGlobalUniqueDeclaration)
		_, isMemberUnique := d.(PMemberUniqueDeclaration)
		canUnique := (isGlobalUnique && !map_.isGlobal) || (isMemberUnique && !map_.isMember)
		if clash := x.CheckUnique(d, inScope && canUnique); clash.IsDefined() {
			out = append(out, rt.T2[PDeclaration, PDeclaration](d, clash.Get()))
		}
	}
	return out
}

// NewRef is def newRef(idnuse: PIdnUseName[_]).
func (x *DeclarationMap) NewRef(idnuse PIdnUseName) {
	// assert(idnuse.decls.isEmpty, s"Encountered new `PIdnUseName` which wasn't new (${idnuse.name} at ${idnuse.pos._1}). This can happen when PAst nodes are not properly copied (e.g. with `deepCopyAll`) but instead alias.")
	if ds, ok := x.decls.Lookup(idnuse.Name()); ok {
		for _, d := range ds.ToSeq() {
			idnuse.NewDecl(d)
		}
	}
	x.refs.GetOrElseUpdate(idnuse.Name(), func() *rt.Buffer[PIdnUseName] { return rt.NewBuffer[PIdnUseName]() }).Append(idnuse)
}

// Clear is def clear().
func (x *DeclarationMap) Clear() {
	x.decls.Clear()
	x.unique.Clear()
	x.refs.Clear()
}

// Keys is def keys = decls.keys.
func (x *DeclarationMap) Keys() []string { return x.decls.Keys() }

// NameAnalyser is the case class NameAnalyser().
//
// Resolves identifiers to their declaration. The important traits that relate to this are:
// - `PDeclaration` marks a declaration of an identifier.
// - `PIdnUseName` marks a use of an identifier (should be resolved).
//
// - `PScope` marks a scope.
// - `PMember <: PScope` marks a member scope.
// - `PLocalDeclaration`: a declaration that is visible within the containing scope.
// - `PMemberDeclaration`: a declaration that is visible within the containing member.
// - `PGlobalDeclaration`: a declaration that is visible within the program.
//
// - `PBackwardDeclaration`: a declaration that can be referenced before it is declared.
// - `POverridesDeclaration`: a declaration that overrides any other previously seen declarations.
//
// - `PScopeUniqueDeclaration`: marks a declaration as unique within the scope.
// - `PMemberUniqueDeclaration`: marks a declaration as unique within the member.
// - `PGlobalUniqueDeclaration`: marks a declaration as unique within the program.
//
// - `PNameAnalyserOpaque` marks a scope as opaque (should not be traversed by the name analyser).
type NameAnalyser struct {
    sourceNames *sourceNameAnalyserOwner
	// To record error messages
	messages             []*FastMessage
	globalDeclarationMap *DeclarationMap

	/* [2014-11-13 Malte] Changed localDeclarationMaps to be a map from PScope.Id
	 * instead of from PScope directly. This was necessary in order to support
	 * changing PScopes during type-checking, e.g., when changing the type of a
	 * variable bound by a let-expression. This change (potentially) affects the
	 * hashcode of the let-expression (which is a PScope), which in turn affects
	 * localDeclarationMaps because such that the value stored for scope cannot
	 * be retrieved anymore.
	 */
	localDeclarationMaps *rt.MutMap[PScope_Id, *DeclarationMap]
	namesInScope_        *rt.MutSet[string]
}

func NewNameAnalyser() *NameAnalyser {
	return &NameAnalyser{
		globalDeclarationMap: newEmptyDeclarationMap(false, true),
		localDeclarationMaps: rt.NewMutMap[PScope_Id, *DeclarationMap](),
		namesInScope_:        rt.NewMutSet[string](),
	}
}
func (x *NameAnalyser) Messages() []*FastMessage {
    if x.sourceNames!=nil{
        o,k:=sourceNameAnalyserFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser messages"})}
        return o.messages.Values()
    }
    return x.messages
}
func (x *NameAnalyser) SetMessages(v []*FastMessage) {
    if x.sourceNames!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser native message projection"})}
    x.messages=v
}
func (*NameAnalyser) ProductPrefix() string { return "NameAnalyser" }
func (x *NameAnalyser) ProductElements() []any { return []any{} }

// Success is def success: Boolean = messages.isEmpty || messages.forall(m => !m.error).
func (x *NameAnalyser) Success() bool {
    if x.sourceNames!=nil{v,k:=sourceNameAnalyserSuccess(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser success"})};return v}
	return len(x.messages) == 0 || rt.Forall(x.messages, func(m *FastMessage) bool { return !m.Error() })
}

// GlobalDefinitions is def globalDefinitions(name: String): Seq[PDeclaration].
// Resolves the global declaration to which the given identifier `name` refers.
func (x *NameAnalyser) GlobalDefinitions(name string) []PDeclaration {
    if x.sourceNames!=nil{v,k:=sourceNameAnalyserGlobalDefinitions(x,name);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser globals"})};return v.Values()}
	if ds, ok := x.globalDeclarationMap.Decls().Lookup(name); ok {
		return ds.ToSeq()
	}
	return nil
}

// Reset is def reset(): Unit.
func (x *NameAnalyser) Reset() {
    if x.sourceNames!=nil{if !sourceNameAnalyserReset(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser reset"})};return}
	x.globalDeclarationMap.Clear()
	x.localDeclarationMaps.Clear()
	x.namesInScope_.Clear()
}

// Check is def check(g: PNode, target: Option[PNode], initialCurScope: PScope = null): Unit.
func (x *NameAnalyser) Check(g PNode, target rt.Option[PNode], initialCurScope PScope) {
    if x.sourceNames!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser selected visitor pending"})}
	curScope := initialCurScope
	getMap := func() *DeclarationMap {
		if curScope != nil {
			return x.localDeclarationMaps.Get(curScope.ScopeId()).Get()
		}
		return x.globalDeclarationMap
	}
	var scopeStack []PScope
	opaque := 0
	nodeDownNameCollectorVisitor := rt.NewPartialFunction(func(n PNode) bool {
		switch n.(type) {
		case PDeclaration:
			return true
		case PScope:
			return true
		case PIdnUseName:
			return true
		case PNameAnalyserOpaque:
			return true
		default:
			return target.IsDefined()
		}
	}, func(n PNode) {
		if target.IsDefined() && rt.Equal(n, target.Get()) {
			for _, k := range getMap().Keys() {
				x.namesInScope_.Add(k)
			}
		}
		switch n.(type) {
		case PNameAnalyserOpaque:
			opaque++
		default:
			if opaque > 0 {
				// opaque scope: do not collect
			} else if d, ok := n.(PDeclaration); ok {
				// Add to declaration map
				localDecls := getMap()
				localDecls.NewDecl(d)
				clashing := localDecls.CheckUnique(d, true)
				if clashing.IsDefined() {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(d.Idndef(), fmt.Sprintf("duplicate identifier `%s` at %s and at %s", d.Idndef().Name(), rt.Str(d.Idndef().Pos().F1), rt.Str(clashing.Get().Idndef().Pos().F1)), true, true))
				}
			} else if i, ok := n.(PIdnUseName); ok && target.IsEmpty() {
				getMap().NewRef(i)
			}
		}
		if opaque == 0 {
			if s, ok := n.(PScope); ok {
				_, isMember := n.(PMember)
				x.localDeclarationMaps.Put(s.ScopeId(), newEmptyDeclarationMap(isMember, false))
				scopeStack = append(scopeStack, curScope)
				curScope = s
			}
		}
	})
	nodeUpNameCollectorVisitor := rt.NewPartialFunction(func(n PNode) bool {
		switch n.(type) {
		case PScope:
			return true
		case PNameAnalyserOpaque:
			return true
		default:
			return false
		}
	}, func(n PNode) {
		switch n.(type) {
		case PNameAnalyserOpaque:
			opaque--
		default:
			if opaque > 0 {
				// opaque scope: do not collect
			} else if _, ok := n.(PScope); ok {
				popMap := x.localDeclarationMaps.Get(curScope.ScopeId()).Get()
				newScope := scopeStack[len(scopeStack)-1]
				scopeStack = scopeStack[:len(scopeStack)-1]
				curScope = newScope
				clashing := getMap().Merge(popMap)
				for _, c := range clashing {
					x.messages = rt.Concat(x.messages, FastMessaging.Message(c.F1.Idndef(), fmt.Sprintf("duplicate identifier `%s` at %s and at %s", c.F1.Idndef().Name(), rt.Str(c.F1.Idndef().Pos().F1), rt.Str(c.F2.Idndef().Pos().F1)), true, true))
				}
			}
		}
	})
	// find all declarations
	g.Visit2(nodeDownNameCollectorVisitor, nodeUpNameCollectorVisitor)
	// If we started from some inner scope, walk all the way back out to the whole program
	// with a variation of nodeUpNameCollectorVisitor
	if initialCurScope != nil {
		rt.Assert(rt.Equal(initialCurScope, curScope), nil)
		for curScope != nil {
			popMap := x.localDeclarationMaps.Get(curScope.ScopeId()).Get()
			if newScope, ok := PNode_GetAncestor[PScope](curScope).Unpack(); ok {
				curScope = newScope
			} else {
				curScope = nil
			}
			getMap().Merge(popMap)
		}
	}
}

// Run is def run(p: PProgram): Boolean.
func (x *NameAnalyser) Run(p *PProgram) bool {
    if x.sourceNames!=nil{
        result,k:=sourceNameAnalyserRun(x,p);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source NameAnalyser run"})}
        return result
    }
	x.Check(p, rt.None[PNode](), nil)
	return x.Success()
}

// NamesInScope is def namesInScope(n: PNode, target: Option[PNode] = None): Set[String].
func (x *NameAnalyser) NamesInScope(n PNode, target rt.Option[PNode]) rt.Set[string] {
	x.Check(n, target, nil)
	return x.namesInScope_.ToSet().PlusAll(x.globalDeclarationMap.Keys())
}
