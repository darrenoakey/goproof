// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/Translator.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Translator is the case class Translator(program: PProgram, attachDependencyAnalysisInfo: Boolean = false).
//
// Takes an abstract syntax tree after parsing is done and translates it into
// a Viper abstract syntax tree.
//
// [2014-05-08 Malte] The current architecture of the resolver makes it hard
// to detect all malformed ASTs. It is, for example, hard to detect that an
// expression "f > 0", where f is an int-typed field, is malformed.
// The translator can thus not assume that the input tree is completely
// wellformed, and in cases where a malformed tree is detected, it does not
// return a tree, but instead, records error messages using the
// Messaging feature.
//
// attachDependencyAnalysisInfo: whether the translator attaches the infos required by the dependency analysis
// (source infos, dependency types, joins) to the generated nodes. Should only be
// enabled if the dependency analysis is enabled, since it adds overhead.
type Translator struct {
 sourceMembers *sourceTranslatorMembersOwner
	self                         TranslatorOverridable // receives the calls that a subclass may override
	program                      *PProgram
	attachDependencyAnalysisInfo bool
	members                      *rt.MutMap[string, Node]
}

func NewTranslator(program *PProgram, attachDependencyAnalysisInfo bool) *Translator {
	x := &Translator{}
	x.InitTranslator(x, program, attachDependencyAnalysisInfo, rt.NewMutMap[string, Node]())
    if sourcePProgramMarked(program)&&!sourceInitTranslatorMembers(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator members constructor"})}
	return x
}

// TranslatorOverridable lists the members of Translator that Silicon's DebugTranslator overrides.
type TranslatorOverridable interface {
	ExpInternal2(pexp PExp, pos PExp, info Info, dependencyType rt.Option[*DependencyType]) Exp
}

// InitTranslator runs the constructor of Translator for the complete object self. A subclass that overrides
// val members passes its own map.
func (x *Translator) InitTranslator(self TranslatorOverridable, program *PProgram, attachDependencyAnalysisInfo bool, members *rt.MutMap[string, Node]) {
    if x.sourceMembers!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator reinitialization"})}
	x.self = self
	x.program = program
	x.attachDependencyAnalysisInfo = attachDependencyAnalysisInfo
	x.members = members
}
func (x *Translator) Program() *PProgram { return x.program }
func (x *Translator) AttachDependencyAnalysisInfo() bool { return x.attachDependencyAnalysisInfo }
func (x *Translator) GetMembers() *rt.MutMap[string, Node] {
    if x.sourceMembers!=nil||sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator unqualified native member map"})}
    return x.members
}
func (x *Translator) Members() *rt.MutMap[string, Node] {
    if x.sourceMembers!=nil||sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator unqualified native member map"})}
    return x.members
}
func (*Translator) ProductPrefix() string { return "Translator" }
func (x *Translator) ProductElements() []any { return []any{x.program, x.attachDependencyAnalysisInfo} }

// Translate is def translate: Option[Program].
func (x *Translator) Translate() rt.Option[*Program] {
    if sourcePProgramMarked(x.program){
        result,known:=x.sourceTranslateOuter()
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual selected source Translator final Program"})}
        if result.IsEmpty(){return rt.None[*Program]()}
        return rt.Some(result.Get())
    }
	// assert(TypeChecker.messagecount == 0, "Expected previous phases to succeed, but found error messages.") // AS: no longer sharing state with these phases

	pdomains := x.program.Domains()
	pfields := x.program.Fields()
	pfunctions := x.program.Functions()
	ppredicates := x.program.Predicates()
	pmethods := x.program.Methods()
	pextensions := x.program.Extensions()

	/* [2022-03-14 Alessandro] Domain signatures need no be translated first, since signatures of other declarations
	 * like domain functions, and ordinary functions might depend on the domain signature. Especially this is the case
	 * when signatures contain user-defined domain types. The same applies for extensions since they might introduce
	 * new top-level declarations that behave similar as domains. */
	for _, d := range pdomains {
		x.translateMemberSignature(d)
	}
	for _, e := range pextensions {
		x.translateMemberSignature2(e)
	}

	/* [2022-03-14 Alessandro] Following signatures can be translated independently of each other but must be translated
	 * after signatures of domains and extensions because of the above mentioned reasons. */
	for _, d := range pdomains {
		for _, f := range d.Funcs() {
			x.translateMemberSignature(f)
		}
	}
	for _, m := range rt.Concat[PMember](rt.Up[PMember](pfields), rt.Up[PMember](pfunctions), rt.Up[PMember](ppredicates), rt.Up[PMember](pmethods)) {
		x.translateMemberSignature(m)
	}

	/* [2022-03-14 Alessandro] After the signatures are translated, the actual full translations can be done
	 * independently of each other. */
	extensions := rt.Map1(pextensions, func(e PExtender) Member { return x.translate(e) })
	var domains []*Domain
	for _, d := range pdomains {
		domains = append(domains, x.translate3(d))
	}
	for _, e := range extensions {
		if t, ok := e.(*Domain); ok {
			domains = append(domains, t)
		}
	}
	var fields []*Field
	for _, pf := range pfields {
		for _, f := range pf.Fields().ToSeq() {
			fields = append(fields, x.translate7(f))
		}
	}
	for _, e := range extensions {
		if t, ok := e.(*Field); ok {
			fields = append(fields, t)
		}
	}
	var functions []*Function
	for _, f := range pfunctions {
		functions = append(functions, x.translate5(f))
	}
	for _, e := range extensions {
		if t, ok := e.(*Function); ok {
			functions = append(functions, t)
		}
	}
	var predicates []*Predicate
	for _, p := range ppredicates {
		predicates = append(predicates, x.translate6(p))
	}
	for _, e := range extensions {
		if t, ok := e.(*Predicate); ok {
			predicates = append(predicates, t)
		}
	}
	var methods []*Method
	for _, m := range pmethods {
		methods = append(methods, x.translate2(m))
	}
	for _, e := range extensions {
		if t, ok := e.(*Method); ok {
			methods = append(methods, t)
		}
	}
	var extensionMembers []ExtensionMember
	for _, e := range extensions {
		if t, ok := e.(ExtensionMember); ok {
			extensionMembers = append(extensionMembers, t)
		}
	}

	finalProgram := ImpureAssumeRewriter.RewriteAssumes(NewProgram(domains, fields, functions, predicates, methods, extensionMembers, TranslatorObj.LiftWhere(x.program), NoInfo, NoTrafos))

	Node_DeepCollect(finalProgram, func(n Node) (struct{}, bool) {
		switch v := n.(type) {
		case *ForPerm:
			Consistency.CheckForPermArguments(v, finalProgram)
			return struct{}{}, true
		case *Trigger:
			Consistency.CheckTriggers(v, finalProgram)
			return struct{}{}, true
		}
		return struct{}{}, false
	})

	if len(Consistency.messages) == 0 {
		return rt.Some(finalProgram) // all error messages generated during translation should be Consistency messages
	}
	return rt.None[*Program]()
}

// translate is private def translate(t: PExtender): Member.
func (x *Translator) translate(t PExtender) Member {
	return t.TranslateMember(x)
}

// translate2 is private def translate(m: PMethod): Method.
func (x *Translator) translate2(pm *PMethod) *Method {
    if pm.sourceMethod!=nil{return x.sourceTranslateMethod(pm)}
	m := x.findMethod(pm.Idndef())
	var newBody rt.Option[*Seqn]
	if pm.Body().IsDefined() {
		newBody = rt.Some(rt.As[*Seqn](x.Stmt(rt.As[PStmt](pm.Body().Get()))))
	}
	var postconditionType *DependencyType = ImplicitPostcondition.AsDepType()
	if pm.Body().IsEmpty() {
		postconditionType = ExplicitPostcondition.AsDepType()
	}
	finalMethod := NewMethod(m.Name(), rt.CastSeq[*LocalVarDecl](m.FormalArgs()), m.FormalReturns(),
		rt.Map1(pm.Pres().ToSeq(), func(p *PSpecification) Exp { return x.Exp2(p.E(), rt.Some(Precondition.AsDepType())) }),
		rt.Map1(pm.Posts().ToSeq(), func(p *PSpecification) Exp { return x.Exp2(p.E(), rt.Some(postconditionType)) }),
		newBody, m.Pos(), m.Info(), m.ErrT())
	x.memberUpdate(m.Name(), finalMethod)
	return finalMethod
}

// translate3 is private def translate(d: PDomain): Domain.
func (x *Translator) translate3(pd *PDomain) *Domain {
    if pd.sourceDomain!=nil{return x.sourceTranslateDomain(pd)}
	d := x.findDomain(pd.Idndef())
	var interps rt.Option[rt.Map[string, string]]
	if pd.Interpretations().IsDefined() {
		interps = rt.Some(pd.Interpretations().Get().Interps())
	}
	dd := NewDomain(d.Name(),
		rt.Map1(pd.Funcs(), func(f *PDomainFunction) *DomainFunc { return x.findDomainFunction(f.Idndef()) }),
		rt.Map1(pd.Axioms(), func(a *PAxiom) DomainAxiom { return x.translate4(a) }),
		d.TypVars(), interps, d.Pos(), d.Info(), d.ErrT())
	x.memberUpdate(d.Name(), dd)
	return dd
}

// translate4 is private def translate(a: PAxiom): DomainAxiom.
func (x *Translator) translate4(a *PAxiom) DomainAxiom {
	attachMeta := func(createAxiom func(Position, Info, string, ErrorTrafo) DomainAxiom, pos Position, info Info, domainName string, errT ErrorTrafo) DomainAxiom {
		tmpAxiom := createAxiom(pos, info, domainName, errT)
		if x.attachDependencyAnalysisInfo {
			finalInfo := NewConsInfo(tmpAxiom.Info(), NewConsInfo(NewConsInfo(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(tmpAxiom.Exp()), NewDependencyTypeInfo(DomainAxiomObj.AsDepType())), NewSimpleDependencyAnalysisJoin(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(tmpAxiom.Exp()), JoinType.Source(), EdgeType.Down(), false)))
			return createAxiom(pos, finalInfo, domainName, errT)
		}
		return tmpAxiom
	}
	if a.Idndef().IsDefined() {
		name := a.Idndef().Get().Name()
		exp := x.Exp2(a.Exp().E().Inner(), rt.Some(DomainAxiomObj.AsDepType()))
		return attachMeta(func(pos Position, info Info, domainName string, errT ErrorTrafo) DomainAxiom {
			return NewNamedDomainAxiom(name, exp, pos, info, domainName, errT)
		}, TranslatorObj.LiftWhere(a), TranslatorObj.ToInfo(a.Annotations(), a), a.Domain().Idndef().Name(), NoTrafos)
	}
	exp := x.Exp2(a.Exp().E().Inner(), rt.Some(DomainAxiomObj.AsDepType()))
	return attachMeta(func(pos Position, info Info, domainName string, errT ErrorTrafo) DomainAxiom {
		return NewAnonymousDomainAxiom(exp, pos, info, domainName, errT)
	}, TranslatorObj.LiftWhere(a), TranslatorObj.ToInfo(a.Annotations(), a), a.Domain().Idndef().Name(), NoTrafos)
}

// translate5 is private def translate(f: PFunction): Function.
func (x *Translator) translate5(pf *PFunction) *Function {
    if pf.sourceFunction!=nil{return x.sourceTranslateFunction(pf)}
	f := x.findFunction(pf.Idndef())
	var postconditionType *DependencyType = ImplicitPostcondition.AsDepType()
	if pf.Body().IsEmpty() {
		postconditionType = ExplicitPostcondition.AsDepType()
	}
	pres := rt.Map1(pf.Pres().ToSeq(), func(p *PSpecification) Exp { return x.Exp2(p.E(), rt.Some(Precondition.AsDepType())) })
	posts := rt.Map1(pf.Posts().ToSeq(), func(p *PSpecification) Exp { return x.Exp2(p.E(), rt.Some(postconditionType)) })
	var body rt.Option[Exp]
	if pf.Body().IsDefined() {
		body = rt.Some(x.Exp2(rt.As[*PBracedExp](pf.Body().Get()).E().Inner(), rt.Some(FunctionBody.AsDepType())))
	}
	ff := NewFunction(f.Name(), rt.CastSeq[*LocalVarDecl](f.FormalArgs()), f.Typ(), pres, posts, body, f.Pos(), f.Info(), f.ErrT())
	x.memberUpdate(f.Name(), ff)
	return ff
}

// translate6 is private def translate(p: PPredicate): Predicate.
func (x *Translator) translate6(pp *PPredicate) *Predicate {
    if pp.sourcePredicate!=nil{return x.sourceTranslatePredicate(pp)}
	p := x.findPredicate(pp.Idndef())
	var body rt.Option[Exp]
	if pp.Body().IsDefined() {
		body = rt.Some(x.Exp2(rt.As[*PBracedExp](pp.Body().Get()).E().Inner(), rt.Some(Rewrite.AsDepType())))
	}
	pp2 := NewPredicate(p.Name(), rt.CastSeq[*LocalVarDecl](p.FormalArgs()), body, p.Pos(), p.Info(), p.ErrT())
	x.memberUpdate(p.Name(), pp2)
	return pp2
}

// translate7 is private def translate(f: PFieldDecl) = findField(f.idndef).
func (x *Translator) translate7(f *PFieldDecl) *Field {
	return x.findField(f.Idndef())
}

// translateMemberSignature is private def translateMemberSignature(p: PMember): Unit.
//
// Translate the signature of a member, so that it can be looked up later.
//
// TODO (upstream): Get rid of this method!
//   - Passing lots of null references is just asking for trouble
//   - It should no longer be necessary to have this lookup table because, e.g. a
//     method call no longer needs the method node, the method name (as a string)
//     suffices
func (x *Translator) translateMemberSignature(p PMember) {
	for _, decl := range p.Declares() {
        if v,ok:=decl.(*PPredicate);ok&&v.sourcePredicate!=nil{
            name:=decl.Idndef().Name()
            t:=x.sourceTranslatePredicateSignature(p,v,name)
            x.memberPut(decl.Idndef().Name(),t)
            continue
        }
        if f,ok:=decl.(*PFunction);ok&&f.sourceFunction!=nil{
            name:=decl.Idndef().Name()
            t:=x.sourceTranslateFunctionSignature(p,f,name)
            x.memberPut(decl.Idndef().Name(),t)
            continue
        }
        if m,ok:=decl.(*PMethod);ok&&m.sourceMethod!=nil{
            name:=decl.Idndef().Name()
            t:=x.sourceTranslateMethodSignature(p,m,name)
            x.memberPut(decl.Idndef().Name(),t)
            continue
        }
        if d,ok:=decl.(*PDomainFunction);ok&&d.sourceDomainFunction!=nil{
            name:=decl.Idndef().Name()
            t:=x.sourceTranslateDomainFunctionSignature(p,d,name)
            x.memberPut(decl.Idndef().Name(),t)
            continue
        }
        if d,ok:=decl.(*PDomain);ok&&d.sourceDomain!=nil{
            name:=decl.Idndef().Name()
            t:=x.sourceTranslateDomainSignature(p,d,name)
            x.memberPut(decl.Idndef().Name(),t)
            continue
        }
		pos := TranslatorObj.LiftWhere(decl)
		name := decl.Idndef().Name()
		var t Node
		switch d := decl.(type) {
		case *PFieldDecl:
			t = NewField(name, x.Ttyp(d.Typ()), pos, TranslatorObj.ToInfo(p.Annotations(), d), NoTrafos)
		case *PFunction:
			t = NewFunction(name, rt.Map1(d.FormalArgs(), func(a PAnyFormalArgDecl) *LocalVarDecl { return x.LiftArgDecl(rt.As[*PFormalArgDecl](a)) }), x.Ttyp(d.ResultType()), nil, nil, rt.None[Exp](), pos, TranslatorObj.ToInfo(p.Annotations(), d), NoTrafos)
		case *PDomainFunction:
			unique := d.Unique().IsDefined()
			t = NewDomainFunc(name, rt.Map1(d.FormalArgs(), x.LiftAnyArgDecl), x.Ttyp(d.ResultType()), unique, d.Interpretation().Map(func(i *PDomainFunctionInterpretation) string { return i.I().Str() }), pos, TranslatorObj.ToInfo(p.Annotations(), d), d.Domain().Idndef().Name(), NoTrafos)
		case *PDomain:
			var typVars []*TypeVar
			if d.TypVars().IsDefined() {
				typVars = rt.Map1(d.TypVars().Get().Inner().ToSeq(), func(tv *PTypeVarDecl) *TypeVar { return NewTypeVar(tv.Idndef().Name()) })
			}
			var interps rt.Option[rt.Map[string, string]]
			if d.Interpretations().IsDefined() {
				interps = rt.Some(d.Interpretations().Get().Interps())
			}
			t = NewDomain(name, nil, nil, typVars, interps, pos, TranslatorObj.ToInfo(p.Annotations(), d), NoTrafos)
		case *PPredicate:
			t = NewPredicate(name, rt.Map1(d.FormalArgs(), func(a PAnyFormalArgDecl) *LocalVarDecl { return x.LiftArgDecl(rt.As[*PFormalArgDecl](a)) }), rt.None[Exp](), pos, TranslatorObj.ToInfo(p.Annotations(), d), NoTrafos)
		case *PMethod:
			t = NewMethod(name, rt.Map1(d.FormalArgs(), func(a PAnyFormalArgDecl) *LocalVarDecl { return x.LiftArgDecl(rt.As[*PFormalArgDecl](a)) }), rt.Map1(d.FormalReturns(), x.LiftReturnDecl), nil, nil, rt.None[*Seqn](), pos, TranslatorObj.ToInfo(p.Annotations(), d), NoTrafos)
		default:
			panic(rt.NewMatchError(decl))
		}
		x.memberPut(decl.Idndef().Name(), t)
	}
}

// translateMemberSignature2 is private def translateMemberSignature(p: PExtender): Unit.
func (x *Translator) translateMemberSignature2(p PExtender) {
	if _, ok := p.(PMember); ok {
		l := p.TranslateMemberSignature(x)
		x.memberPut(l.Name(), l)
		return
	}
	panic(rt.NewMatchError(p))
}

// Helper methods that can be called if one knows what 'id' refers to
func (x *Translator) findDomain(id PIdentifier) *Domain {
	return rt.As[*Domain](x.memberApply(id.Name()))
}
func (x *Translator) findField(id PIdentifier) *Field {
	return rt.As[*Field](x.memberApply(id.Name()))
}
func (x *Translator) findFunction(id PIdentifier) *Function {
	return rt.As[*Function](x.memberApply(id.Name()))
}
func (x *Translator) findDomainFunction(id PIdentifier) *DomainFunc {
	return rt.As[*DomainFunc](x.memberApply(id.Name()))
}
func (x *Translator) findPredicate(id PIdentifier) *Predicate {
	return rt.As[*Predicate](x.memberApply(id.Name()))
}
func (x *Translator) findMethod(id PIdentifier) *Method {
	return rt.As[*Method](x.memberApply(id.Name()))
}

// Stmt is def stmt(pStmt: PStmt): Stmt (takes a `PStmt` and turns it into a `Stmt`).
func (x *Translator) Stmt(pStmt PStmt) Stmt {
    sourceMode:=sourcePProgramMarked(x.program)
    var pos Position
    if !sourceMode{pos=TranslatorObj.LiftWhere(pStmt)}
    position:=func()Position{
        if sourceMode{return TranslatorObj.LiftWhere(pStmt)}
        return pos
    }
    var s PStmt
    var info Info
    if sourceMode{
        if _,k:=sourcePProgramFields(x.program);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator statement Program owner"})}
        var known bool
        s,info,known=sourceTranslatorStmtPrefix(pStmt)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator statement annotation"})}
    }else{
        var annotations rt.Map[string,[]string]
        s,annotations=x.ExtractAnnotationFromStmt(pStmt)
        sourcePNodeInfo:=NewSourcePNodeInfo(pStmt)
        info=sourcePNodeInfo
        if annotations.NonEmpty(){info=NewConsInfo(sourcePNodeInfo,NewAnnotationInfo(annotations))}
    }
	attachMeta := func(createStmt func(Position, Info, ErrorTrafo) Stmt, pos_ Position, info_ Info, errT ErrorTrafo) Stmt {
        tmpStmt := createStmt(pos_, info_, errT)
        if x.attachDependencyAnalysisInfo {
            if sourceMode{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator statement dependency info"})}
			finalInfo := MakeInfoPair.Apply(MakeInfoPair.Apply(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(tmpStmt), DependencyTypeInfoObj.GetDependencyTypeInfo(tmpStmt)), tmpStmt.Info())
			return createStmt(pos_, finalInfo, errT)
		}
		return tmpStmt
	}
	switch st := s.(type) {
	case *PAssign:
        if st.sourceAssignment!=nil{return x.sourceTranslateAssignment(st,position,info,attachMeta)}
		targets := st.Targets()
		if c, ok := st.Rhs().(*PCall); ok {
			if _, isMethod := x.memberApply(c.Idnref().Name()).(*Method); isMethod {
				return x.MethodCallAssign(s, targets.ToSeq(), func(ts []*LocalVar) Stmt {
					arg1 := x.findMethod(c.Idnref())
					arg2 := rt.Map1(c.Args(), func(a PExp) Exp { return x.Exp(a) })
					return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
						return MethodCallObj.Apply(arg1, arg2, ts, p, i, e)
					}, position(), info, NoTrafos)
				})
			}
		}
		if targets.Length() != 1 {
			panic(rt.NewRuntimeException("Found non-unary target of assignment"))
		}
		if ne, ok := st.Rhs().(*PNewExp); ok {
			var fields []*Field
			if ne.Fields().Inner().IsLeft() {
				// Note that this will not use any fields that extensions declare
				for _, pf := range x.program.Fields() {
					for _, f := range pf.Fields().ToSeq() {
						fields = append(fields, x.translate7(f))
					}
				}
			} else {
				for _, f := range ne.Fields().Inner().RightGet().ToSeq() {
					fields = append(fields, x.findField(f))
				}
			}
			return x.MethodCallAssign(s, []PAssignTarget{targets.Head()}, func(ts []*LocalVar) Stmt {
				return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
					return NewNewStmt(ts[0], fields, p, i, e)
				}, position(), info, NoTrafos)
			})
		}
		switch head := targets.Head().(type) {
		case *PIdnUseExp:
			decl := rt.As[PAssignableVarDecl](head.Decl().Get())
			arg1 := NewLocalVar(head.Name(), x.Ttyp(decl.Typ()), position(), NewSourcePNodeInfo(head), NoTrafos)
			arg2 := x.Exp(st.Rhs())
			return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
				return NewLocalVarAssign(arg1, arg2, p, i, e)
			}, position(), info, NoTrafos)
		case *PFieldAccess:
			arg1 := NewFieldAccess(x.Exp(head.Rcv()), x.findField(head.FieldIdnref()), TranslatorObj.LiftWhere(head), NewSourcePNodeInfo(head), NoTrafos)
			arg2 := x.Exp(st.Rhs())
			return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
				return NewFieldAssign(arg1, arg2, p, i, e)
			}, position(), info, NoTrafos)
		}
		panic(rt.NewMatchError(s))
	case *PVars:
        if st.sourceVars!=nil{return x.sourceTranslateVars(st)}
		// there are no declarations in the Viper AST; rather they are part of the scope signature
		if st.Assign().IsDefined() {
			return x.Stmt(st.Assign().Get())
		}
		return Statements.EmptyStmt()
	case *PSeqn:
        if st.sourceSeqn!=nil{
            fields,known:=x.sourceTranslateSeqnFields(st);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn translation"})}
            return attachMeta(func(p Position,i Info,e ErrorTrafo)Stmt{
                result,known:=newSourceParsedSeqn(fields,p,i,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn constructor"})};return result
            },position(),info,NoTrafos)
        }
		seqn := st.Ss().Inner().ToSeq()
		var locals []*LocalVarDecl
		for _, l := range seqn {
			if lv, ok := l.(*PVars); ok {
				for _, v := range lv.Vars().ToSeq() {
					locals = append(locals, NewLocalVarDecl(v.Idndef().Name(), x.Ttyp(v.Typ()), TranslatorObj.LiftWhere(lv), NewSourcePNodeInfo(v), NoTrafos))
				}
			}
		}
		var stmts []Stmt
		for _, l := range seqn {
			if _, isSkip := l.(*PSkip); !isSkip {
				stmts = append(stmts, x.Stmt(l))
			}
		}
		arg1 := rt.Up[Declaration](locals)
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewSeqn(stmts, arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PFold:
		arg1 := rt.As[*PredicateAccessPredicate](x.Exp2(st.E(), rt.Some(Rewrite.AsDepType())))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewFold(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PUnfold:
		arg1 := rt.As[*PredicateAccessPredicate](x.Exp2(st.E(), rt.Some(Rewrite.AsDepType())))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewUnfold(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PPackageWand:
        if sourceMode{return x.sourceTranslatePackageWand(st,position,info,attachMeta)}
		wand := rt.As[*MagicWand](x.Exp2(st.E(), rt.Some(Rewrite.AsDepType())))
		proof := Statements.EmptyStmt()
		if st.ProofScript().IsDefined() {
			proof = rt.As[*Seqn](x.Stmt(st.ProofScript().Get()))
		}
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewPackage(wand, proof, p, i, e)
		}, position(), info, NoTrafos)
	case *PApplyWand:
		arg1 := rt.As[*MagicWand](x.Exp2(st.E(), rt.Some(Rewrite.AsDepType())))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewApply(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PInhale:
		arg1 := x.Exp2(st.E(), rt.Some(DependencyTypeObj.ExplicitAssumption()))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewInhale(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PAssume:
		arg1 := x.Exp2(st.E(), rt.Some(DependencyTypeObj.ExplicitAssumption()))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewAssume(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PExhale:
		arg1 := x.Exp2(st.E(), rt.Some(DependencyTypeObj.ExplicitAssertion()))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewExhale(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PAssert:
		arg1 := x.Exp2(st.E(), rt.Some(DependencyTypeObj.ExplicitAssertion()))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewAssert(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PLabel:
        if st.sourceLabel!=nil{
            o,known:=sourcePLabelFields(st);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label fields"})}
            name:=st.Idndef().Name()
            invs,known:=sourcePDelimitedToSeq(o.invs);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label invs"})}
            expressions:=sourcewriterlist.Map(invs,func(inv *PSpecification)PExp{return inv.E()})
            mapped:=sourcewriterlist.Map(expressions,x.Exp)
            return attachMeta(func(p Position,i Info,e ErrorTrafo)Stmt{
                result,known:=newSourceParsedLabel(name,mapped,p,i,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label constructor"})};return result
            },position(),info,NoTrafos)
        }
		arg1 := st.Idndef().Name()
		arg2 := rt.Map1(st.Invs().ToSeq(), func(inv *PSpecification) Exp { return x.Exp(inv.E()) })
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewLabel(arg1, arg2, p, i, e)
		}, position(), info, NoTrafos)
	case *PGoto:
		arg1 := st.Target().Name()
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewGoto(arg1, p, i, e)
		}, position(), info, NoTrafos)
	case *PIf:
        if sourceMode{return x.sourceTranslateIf(st,position,info,attachMeta)}
		cond := x.Exp2(st.Cond().Inner(), rt.Some(PathCondition.AsDepType()))
		thn := rt.As[*Seqn](x.Stmt(st.Thn()))
		els := Statements.EmptyStmt()
		if st.Els().IsDefined() {
			switch elsStmt := x.Stmt(st.Els().Get()).(type) {
			case *Seqn:
				els = elsStmt
			default:
				els = NewSeqn([]Stmt{elsStmt}, nil, elsStmt.Pos(), elsStmt.Info(), NoTrafos)
			}
		}
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewIf(cond, thn, els, p, i, e)
		}, position(), info, NoTrafos)
	case *PElse:
		return x.Stmt(st.Els())
	case *PWhile:
        if sourceMode{
            if !sourcePNodeOwned(st){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While owner"})}
            cond,invariants,body:=st.Cond(),st.Invs(),st.Body()
            condition:=x.Exp2(cond.Inner(),rt.Some(PathCondition.AsDepType()))
            source,known:=sourcePSpecsToSeq(invariants);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While invariant List"})}
            invs:=sourcewriterlist.Map(source,func(inv *PSpecification)Exp{return x.Exp2(inv.E(),rt.Some(LoopInvariant.AsDepType()))})
            block:=rt.As[*Seqn](x.Stmt(body))
            return attachMeta(func(p Position,i Info,e ErrorTrafo)Stmt{
                result,known:=newSourceParsedWhile(condition,invs,block,p,i,e);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While constructor"})};return result
            },position(),info,NoTrafos)
        }
		arg1 := x.Exp2(st.Cond().Inner(), rt.Some(PathCondition.AsDepType()))
		arg2 := rt.Map1(st.Invs().ToSeq(), func(inv *PSpecification) Exp { return x.Exp2(inv.E(), rt.Some(LoopInvariant.AsDepType())) })
		arg3 := rt.As[*Seqn](x.Stmt(st.Body()))
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewWhile(arg1, arg2, arg3, p, i, e)
		}, position(), info, NoTrafos)
	case *PQuasihavoc:
        if sourceMode{return x.sourceTranslateHavoc(st,position,info,attachMeta)}
		var lhs rt.Option[rt.Tuple2[PExp, any]]
		if st.Lhs().IsDefined() {
			lhs = rt.Some(rt.T2[PExp, any](st.Lhs().Get().F1, nil))
		}
		newLhs, newE := x.HavocStmtHelper(lhs, st.E())
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewQuasihavoc(newLhs, newE, p, i, e)
		}, position(), info, NoTrafos)
	case *PQuasihavocall:
        if sourceMode{return x.sourceTranslateHavoc(st,position,info,attachMeta)}
		newVars := rt.Map1(st.Vars().ToSeq(), func(v *PLogicalVarDecl) *LocalVarDecl { return x.LiftLogicalDecl(v) })
		var lhs rt.Option[rt.Tuple2[PExp, any]]
		if st.Lhs().IsDefined() {
			lhs = rt.Some(rt.T2[PExp, any](st.Lhs().Get().F1, nil))
		}
		newLhs, newE := x.HavocStmtHelper(lhs, st.E())
		return attachMeta(func(p Position, i Info, e ErrorTrafo) Stmt {
			return NewQuasihavocall(newVars, newLhs, newE, p, i, e)
		}, position(), info, NoTrafos)
	case PExtender:
        var stmt Stmt
        if sourcePProgramMarked(x.program){
            ref,ok:=st.(*PRefute);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source statement extension translator"})}
            value,known:=sourceTranslatePRefute(x,ref);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Refute statement translator"})}
            stmt=value
        }else{stmt=st.TranslateStmt(x)}
		if x.attachDependencyAnalysisInfo {
            if sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source statement extension dependency metadata"})}
			return rt.As[Stmt](stmt.WithMeta(rt.T3[Position, Info, ErrorTrafo](stmt.Pos(), MakeInfoPair.Apply(MakeInfoPair.Apply(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(stmt), DependencyTypeInfoObj.GetDependencyTypeInfo(stmt)), stmt.Info()), stmt.ErrT())))
		}
		return stmt
	case *PDefine, *PSkip:
		panic(rt.NewRuntimeException(fmt.Sprintf("Found unexpected intermediate statement %s (%s})", rt.Str(s), rt.JavaClassName("viper.silver.parser", s))))
	}
	panic(rt.NewMatchError(s))
}

// MethodCallAssign is def methodCallAssign(errorNode: PNode, targets: Seq[PExp with PAssignTarget], assign: Seq[LocalVar] => Stmt): Stmt.
//
// Translates a simple PAst `a, b, c := methodCall(...)` to an Ast `a, b, c := methodCall(...)`. But if any
// targets are field accesses, then the translation is from `(exprA).f, b, (exprC).g := methodCall(...)` to
//
//	{(scopedDecls: _receiver0, _target0, _receiver2, _target2)
//	  _receiver0 := exprA
//	  _receiver2 := exprC
//	  _target0, b, _target2 := methodCall(...)
//	  _receiver0.f := _target0
//	  _receiver2.g := _target2
//	}
func (x *Translator) MethodCallAssign(errorNode PNode, targets []PAssignTarget, assign func([]*LocalVar) Stmt) Stmt {
	tTargets := rt.Map1(targets, func(t PAssignTarget) Exp { return x.Exp(t.(PExp)) })
	type tmpT struct {
		rcvDecl  *LocalVarDecl
		tgtDecl  *LocalVarDecl
		rcvInit  *LocalVarAssign
		faAssign *FieldAssign
	}
	var tmps []*tmpT
	ts := make([]*LocalVar, len(tTargets))
	for i, t := range tTargets {
		switch v := t.(type) {
		case *LocalVar:
			ts[i] = v
		case *FieldAccess:
			// --- Before the call ---
			rcvDecl := NewLocalVarDecl(fmt.Sprintf("_receiver%d", i), v.Rcv().Typ(), NoPosition, NoInfo, NoTrafos)
			tgtDecl := NewLocalVarDecl(fmt.Sprintf("_target%d", i), v.Typ(), NoPosition, NoInfo, NoTrafos)
			// From the example translation above for the first target the values are:
			// rcvUse: `_receiver0`
			rcvUse := NewLocalVar(rcvDecl.Name(), rcvDecl.Typ(), v.Rcv().Pos(), NoInfo, NoTrafos)
			// rcvInit: `_receiver0 := exprA`
			rcvInit := NewLocalVarAssign(rcvUse, v.Rcv(), v.Rcv().Pos(), NoInfo, NoTrafos)
			// --- After the call ---
			// tgtUse: `_target0`
			tgtUse := NewLocalVar(tgtDecl.Name(), tgtDecl.Typ(), v.Pos(), NoInfo, NoTrafos)
			// rcvFa: `_receiver0.f`
			rcvFa := NewFieldAccess(rcvUse, v.Field(), v.Pos(), v.Info(), NewNodeTrafo(v).Plus(v.ErrT()))
			// faAssign: `_receiver0.f := _target0`
			faAssign := NewFieldAssign(rcvFa, tgtUse, rcvFa.Pos(), NoInfo, NoTrafos)
			tmps = append(tmps, &tmpT{rcvDecl, tgtDecl, rcvInit, faAssign})
			ts[i] = tgtUse
		default:
			panic(rt.NewRuntimeException("Found invalid target of assignment"))
		}
	}
	assn := assign(ts)
	if len(tmps) == 0 {
		return assn
	}
	if !Consistency.NoDuplicates(rt.Map1(tmps, func(t *tmpT) *Field { return rt.As[*FieldAccess](t.faAssign.Lhs()).Field() })) {
		Consistency.messages = rt.Concat(Consistency.messages, FastMessaging.Message(errorNode, "multiple targets which access the same field are not allowed", true, true))
	}
	var dependencyAnalysisInfo Info = NoInfo
	if x.attachDependencyAnalysisInfo {
		dependencyAnalysisInfo = MakeInfoPair.Apply(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(assn), DependencyTypeInfoObj.GetDependencyTypeInfo(assn))
	}
	withDependencyAnalysisInfo := func(s Stmt) Stmt {
		if x.attachDependencyAnalysisInfo {
			return rt.As[Stmt](s.WithMeta(rt.T3[Position, Info, ErrorTrafo](s.Pos(), MakeInfoPair.Apply(s.Info(), dependencyAnalysisInfo), s.ErrT())))
		}
		return s
	}
	var stmts []Stmt
	for _, t := range tmps {
		stmts = append(stmts, withDependencyAnalysisInfo(t.rcvInit))
	}
	stmts = append(stmts, assn)
	for _, t := range tmps {
		stmts = append(stmts, withDependencyAnalysisInfo(t.faAssign))
	}
	var scopedDecls []*LocalVarDecl
	for _, t := range tmps {
		scopedDecls = append(scopedDecls, t.rcvDecl, t.tgtDecl)
	}
	return NewSeqn(stmts, rt.Up[Declaration](scopedDecls), assn.Pos(), MakeInfoPair.Apply(assn.Info(), dependencyAnalysisInfo), NoTrafos)
}

// HavocStmtHelper is def havocStmtHelper(lhs: Option[(PExp, _)], e: PExp): (Option[Exp], ResourceAccess).
// Helper function that translates subexpressions common to a Havoc or Havocall statement
func (x *Translator) HavocStmtHelper(lhs rt.Option[rt.Tuple2[PExp, any]], e PExp) (rt.Option[Exp], ResourceAccess) {
	var newLhs rt.Option[Exp]
	if lhs.IsDefined() {
		newLhs = rt.Some(x.Exp(lhs.Get().F1))
	}
	switch v := x.Exp(e).(type) {
	case *FieldAccess:
		return newLhs, v
	case *PredicateAccessPredicate:
		// A PredicateAccessPredicate is a PredicateResourceAccess combined with
		// a Permission. Havoc expects a ResourceAccess. To make types match,
		// we must extract the PredicateResourceAccess.
		rt.Assert(v.PermExp().IsEmpty() || func() bool { _, ok := v.PermExp().Get().(*FullPerm); return ok }(), func() string { return "assertion failed" })
		return newLhs, v.Loc()
	default:
		if wand, ok := v.(*MagicWand); ok {
			return newLhs, wand
		}
		panic(rt.NewRuntimeException("Can't havoc this kind of expression"))
	}
}

// ExtractAnnotation is def extractAnnotation(pexp: PExp): (PExp, Map[String, Seq[String]]).
func (x *Translator) ExtractAnnotation(pexp PExp) (PExp, rt.Map[string, []string]) {
	if ann, ok := pexp.(*PAnnotatedExp); ok {
		resPexp, innerMap := x.ExtractAnnotation(ann.E())
		values := rt.Map1(ann.Annotation().Values().Inner().ToSeq(), func(s *PStringLiteral) string { return s.Str() })
		if innerMap.Contains(ann.Annotation().Key().Str()) {
			values = rt.Concat(values, innerMap.Apply(ann.Annotation().Key().Str()))
		}
		return resPexp, innerMap.Updated(ann.Annotation().Key().Str(), values)
	}
	return pexp, rt.EmptyMap[string, []string]()
}

// ExtractAnnotationFromStmt is def extractAnnotationFromStmt(pStmt: PStmt): (PStmt, Map[String, Seq[String]]).
func (x *Translator) ExtractAnnotationFromStmt(pStmt PStmt) (PStmt, rt.Map[string, []string]) {
	if ann, ok := pStmt.(*PAnnotatedStmt); ok {
		resPStmt, innerMap := x.ExtractAnnotationFromStmt(ann.Stmt())
		values := rt.Map1(ann.Annotation().Values().Inner().ToSeq(), func(s *PStringLiteral) string { return s.Str() })
		if innerMap.Contains(ann.Annotation().Key().Str()) {
			values = rt.Concat(values, innerMap.Apply(ann.Annotation().Key().Str()))
		}
		return resPStmt, innerMap.Updated(ann.Annotation().Key().Str(), values)
	}
	return pStmt, rt.EmptyMap[string, []string]()
}

// Exp is def exp(parseExp: PExp): Exp = exp(parseExp, None).
func (x *Translator) Exp(parseExp PExp) Exp {
	return x.Exp2(parseExp, rt.None[*DependencyType]())
}

// Exp2 is def exp(parseExp: PExp, dependencyType: Option[DependencyType]): Exp (takes a `PExp` and turns it into an `Exp`).
func (x *Translator) Exp2(parseExp PExp, dependencyType rt.Option[*DependencyType]) Exp {
	pos := parseExp
	pexp, annotationMap := x.ExtractAnnotation(parseExp)
    var sourcePNodeInfo *SourcePNodeInfo
    if sourcePProgramMarked(x.program){
        if _,known:=sourcePProgramFields(x.program);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source translator Program owner"})}
        var known bool
        sourcePNodeInfo,known=sourceNewParsedPNodeInfo(parseExp)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source translator SourcePNodeInfo"})}
    }else{sourcePNodeInfo=NewSourcePNodeInfo(parseExp)}
	info0 := Info(sourcePNodeInfo)
	if annotationMap.Len() > 0 {
		info0 = NewConsInfo(sourcePNodeInfo, NewAnnotationInfo(annotationMap))
	}
	info := info0
	if x.attachDependencyAnalysisInfo && dependencyType.IsDefined() {
		info = MakeInfoPair.Apply(info0, NewDependencyTypeInfo(dependencyType.Get()))
	}
	return x.self.ExpInternal2(pexp, pos, info, dependencyType)
}

// ExpInternal is protected def expInternal(pexp: PExp, pos: PExp, info: Info): Exp.
func (x *Translator) ExpInternal(pexp PExp, pos PExp, info Info) Exp {
	return x.self.ExpInternal2(pexp, pos, info, rt.None[*DependencyType]())
}

// ExpInternal2 is protected def expInternal(pexp: PExp, pos: PExp, info: Info, dependencyType: Option[DependencyType]): Exp.
func (x *Translator) ExpInternal2(pexp PExp, pos PExp, info Info, dependencyType rt.Option[*DependencyType]) Exp {
	goExp := func(parseExp PExp) Exp { return x.Exp2(parseExp, dependencyType) }
	// createExp is the eta-expansion of `C(args)`: the arguments are evaluated once, before attachMeta runs.
	attachMeta := func(createExp func(Position, Info, ErrorTrafo) Exp, pos_ PExp, info_ Info, errT ErrorTrafo) Exp {
		if x.attachDependencyAnalysisInfo {
			finalInfo := MakeInfoPair.Apply(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(createExp(translatorPos(pos_), info_, errT)), info_)
			return createExp(translatorPos(pos_), finalInfo, errT)
		}
		return createExp(translatorPos(pos_), info_, errT)
	}
	meta := func(createExp func(Position, Info, ErrorTrafo) Exp) Exp {
		return attachMeta(createExp, pos, info, NoTrafos)
	}
	// Keep Scala's defensive PLetNestedScope case without making it a PExp.
	switch e := any(pexp).(type) {
	case *PIdnUseExp:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateIdnUse(e,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PIdnUseExp translator"})};return result}
		if _, ok := e.Idnref().Decl().GetOrNil().(PTypedVarDecl); ok {
			arg1 := e.Name()
			arg2 := x.Ttyp(pexp.Typ())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewLocalVar(arg1, arg2, p, i, errT) })
		}
		// A malformed AST where a field, function or other declaration is used as a variable.
		// Should have been caught by the type checker.
		panic(rt.NewRuntimeException("should not occur in type-checked program"))
	case PBinExp:
        if sourcePProgramMarked(x.program){return x.sourceTranslateBinary(e,goExp,meta)}
		l := goExp(e.Left())
		r := goExp(e.Right())
		switch e.Op().Rs() {
		case PlusObj:
			switch r.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAdd(l, r, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermAdd(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException("should not occur in type-checked program"))
		case PSymOp_MinusObj:
			switch r.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSub(l, r, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermSub(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException("should not occur in type-checked program"))
		case MulObj:
			switch r.Typ().(type) {
			case *IntT:
				switch l.Typ().(type) {
				case *IntT:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMul(l, r, p, i, errT) })
				case *PermT:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewIntPermMul(r, l, p, i, errT) })
				}
			case *PermT:
				switch l.Typ().(type) {
				case *IntT:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewIntPermMul(l, r, p, i, errT) })
				case *PermT:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermMul(l, r, p, i, errT) })
				}
			}
			panic(rt.NewRuntimeException("should not occur in type-checked program"))
		case DivObj:
			switch l.Typ().(type) {
			case *PermT:
				switch r.Typ().(type) {
				case *IntT:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermDiv(l, r, p, i, errT) })
				case *PermT:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermPermDiv(l, r, p, i, errT) })
				}
				panic(rt.NewMatchError(r.Typ()))
			case *IntT:
				rt.Assert(rt.Equal(r.Typ(), Int), func() string { return "assertion failed" })
				if rt.Equal(x.Ttyp(pexp.Typ()), Int) {
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewDiv(l, r, p, i, errT) })
				}
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewFractionalPerm(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException("should not occur in type-checked program"))
		case ArithDiv:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewDiv(l, r, p, i, errT) })
		case ModObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMod(l, r, p, i, errT) })
		case Lt:
			switch l.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewLtCmp(l, r, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermLtCmp(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException("unexpected type"))
		case Le:
			switch l.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewLeCmp(l, r, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermLeCmp(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException("unexpected type"))
		case Gt:
			switch l.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewGtCmp(l, r, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermGtCmp(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException(fmt.Sprintf("unexpected type %s", rt.Str(l.Typ()))))
		case Ge:
			switch l.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewGeCmp(l, r, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermGeCmp(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException("unexpected type"))
		case EqEq:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEqCmp(l, r, p, i, errT) })
		case Ne:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewNeCmp(l, r, p, i, errT) })
		case ImpliesObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewImplies(l, r, p, i, errT) })
		case WandObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMagicWand(l, r, p, i, errT) })
		case Iff:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEqCmp(l, r, p, i, errT) })
		case AndAnd:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnd(l, r, p, i, errT) })
		case OrOr:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewOr(l, r, p, i, errT) })
		case In:
			switch e.Right().Typ().(type) {
			case *PSeqType:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqContains(l, r, p, i, errT) })
			case *PMapType:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMapContains(l, r, p, i, errT) })
			case *PSetType, *PMultisetType:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetContains(l, r, p, i, errT) })
			}
			panic(rt.NewRuntimeException(fmt.Sprintf("unexpected type %s", rt.Str(e.Right().Typ()))))
		case AppendObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqAppend(l, r, p, i, errT) })
		case Subset:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetSubset(l, r, p, i, errT) })
		case Intersection:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetIntersection(l, r, p, i, errT) })
		case Union:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetUnion(l, r, p, i, errT) })
		case Setminus:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetMinus(l, r, p, i, errT) })
		}
		panic(rt.NewRuntimeException(fmt.Sprintf("unexpected operator %s", rt.Str(e.Op()))))
	case *PUnExp:
        if sourcePProgramMarked(x.program){return sourceTranslateUnary(e,goExp,meta)}
		e2 := goExp(e.Exp())
		switch e.Op().Rs() {
		case Neg:
			switch e2.Typ().(type) {
			case *IntT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMinus(e2, p, i, errT) })
			case *PermT:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermMinus(e2, p, i, errT) })
			}
			panic(rt.NewRuntimeException("unexpected type"))
		case NotObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewNot(e2, p, i, errT) })
		}
		panic(rt.NewMatchError(e.Op().Rs()))
	case *PInhaleExhaleExp:
		arg1 := goExp(e.In())
		arg2 := goExp(e.Ex())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewInhaleExhaleExp(arg1, arg2, p, i, errT) })
	case *PIntLit:
		arg1 := e.I()
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewIntLit(arg1, p, i, errT) })
	case *PResultLit:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateResult(e,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PResultLit translator"})};return result}
		// find function
		fn := PNode_GetAncestor[*PFunction](e).Get()
		arg1 := x.Ttyp(fn.Typ().(interface{ ResultType() PType }).ResultType())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewResult(arg1, p, i, errT) })
	case *PBoolLit:
		if e.B() {
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewTrueLit(p, i, errT) })
		}
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewFalseLit(p, i, errT) })
	case *PNullLit:
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewNullLit(p, i, errT) })
	case *PFieldAccess:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateFieldAccess(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PFieldAccess translator"})};return result}
		arg1 := goExp(e.Rcv())
		arg2 := x.findField(e.FieldIdnref())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewFieldAccess(arg1, arg2, p, i, errT) })
	case *PMagicWandExp:
		arg1 := goExp(e.Left())
		arg2 := goExp(e.Right())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMagicWand(arg1, arg2, p, i, errT) })
	case *PCall:
        if e.sourceCall!=nil{return x.sourceTranslatePCall(e,pos,info,goExp,meta)}
		switch f := x.memberApply(e.Idnref().Name()).(type) {
		case *Function:
			arg1 := rt.Map1(e.Args(), func(a PExp) Exp { return goExp(a) })
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return FuncAppObj.Apply(f, arg1, p, i, errT) })
		case *DomainFunc:
			actualArgs := rt.Map1(e.Args(), func(a PExp) Exp { return goExp(a) })
			/* TODO (upstream): Not used - problem?*/
			if e.DomainSubstitution().IsDefined() {
				ps := e.DomainSubstitution().Get()
				s := rt.MapFromSeq(rt.Map1(ps.M().Entries(), func(kv rt.Tuple2[string, PType]) rt.Tuple2[*TypeVar, Type] {
					return rt.T2[*TypeVar, Type](NewTypeVar(kv.F1), x.Ttyp(kv.F2))
				}))
				d := rt.As[*Domain](x.memberApply(f.DomainName()))
				rt.Assert(s.KeySet().SubsetOf(rt.SetOf(d.TypVars()...)), func() string { return "assertion failed" })
				sp := s // completeWithDefault(d.typVars,s)
				rt.Assert(rt.Equal(rt.SetOf(sp.Keys()...), rt.SetOf(d.TypVars()...)), func() string { return "assertion failed" })
				if f.Interpretation().IsDefined() {
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return BackendFuncAppObj.Apply(f, actualArgs, p, i, errT) })
				}
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return DomainFuncAppObj.Apply(f, actualArgs, sp, p, i, errT) })
			}
			panic(rt.NewRuntimeException("type unification error - should report and not crash"))
		case *Predicate:
			inner := NewPredicateAccess(rt.Map1(e.Args(), func(a PExp) Exp { return goExp(a) }), x.findPredicate(e.Idnref()).Name(), translatorPos(pos), info, NoTrafos)
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPredicateAccessPredicate(inner, rt.None[Exp](), p, i, errT) })
		}
		panic(rt.NewRuntimeException("unexpected reference to non-function"))
	case *PNewExp:
		panic(rt.NewRuntimeException("unexpected `new` expression"))
	case *PUnfolding:
		arg1 := rt.As[*PredicateAccessPredicate](goExp(e.Acc()))
		arg2 := goExp(e.Exp())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewUnfolding(arg1, arg2, p, i, errT) })
	case *PApplying:
		arg1 := rt.As[*MagicWand](goExp(e.Wand()))
		arg2 := goExp(e.Exp())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewApplying(arg1, arg2, p, i, errT) })
	case *PAsserting:
		arg1 := goExp(e.A())
		arg2 := goExp(e.Exp())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAsserting(arg1, arg2, p, i, errT) })
	case *PLet:
        if sourcePProgramMarked(x.program){if _,k:=sourcePLetFields(e);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLet translator"})}}
		arg1 := x.LiftLogicalDecl(e.Decl())
		arg2 := goExp(e.Exp().Inner())
		arg3 := goExp(e.NestedScope().Body())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp {
            if sourcePProgramMarked(x.program){v,k:=sourceNewSilverLet(arg1,arg2,arg3,p,i,errT);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Let constructor"})};return v}
            return NewLet(arg1,arg2,arg3,p,i,errT)
        })
	case *PLetNestedScope:
		panic(rt.NewRuntimeException("unexpected node PLetNestedScope, should only occur as a direct child of PLet nodes"))
	case *PExists:
        if sourcePQuantifierMarked(e){return x.sourceTranslatePQuantifier(e,goExp,meta)}
		ts := rt.Map1(e.Triggers(), func(t *PTrigger) *Trigger {
			return NewTrigger(rt.Map1(t.Exp().Inner().ToSeq(), func(a PExp) Exp {
				translated := goExp(a)
				if inner, ok := translated.(*PredicateAccessPredicate); ok {
					return inner.Loc()
				}
				return translated
			}), TranslatorObj.LiftWhere(t), NoInfo, NoTrafos)
		})
		arg1 := rt.Map1(e.Vars().ToSeq(), func(v *PLogicalVarDecl) *LocalVarDecl { return x.LiftLogicalDecl(v) })
		arg2 := goExp(e.Body())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewExists(arg1, ts, arg2, p, i, errT) })
	case *PForall:
        if sourcePQuantifierMarked(e){return x.sourceTranslatePQuantifier(e,goExp,meta)}
		ts := rt.Map1(e.Triggers(), func(t *PTrigger) *Trigger {
			return NewTrigger(rt.Map1(t.Exp().Inner().ToSeq(), func(a PExp) Exp {
				translated := goExp(a)
				if inner, ok := translated.(*PredicateAccessPredicate); ok {
					return inner.Loc()
				}
				return translated
			}), TranslatorObj.LiftWhere(t), NoInfo, NoTrafos)
		})
		arg1 := rt.Map1(e.Vars().ToSeq(), func(v *PLogicalVarDecl) *LocalVarDecl { return x.LiftLogicalDecl(v) })
		arg2 := goExp(e.Body())
		fa := meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewForall(arg1, ts, arg2, p, i, errT) })
		if fa.IsPure() {
			return fa
		}
		desugaredForalls := QuantifiedPermissions.DesugarSourceQuantifiedPermissionSyntax(rt.As[*Forall](fa))
		result := Exp(desugaredForalls[0])
		for _, forall := range desugaredForalls[1:] {
			result = NewAnd(result, forall, fa.Pos(), fa.Info(), fa.ErrT())
		}
		return result
	case *PForPerm:
        if sourcePQuantifierMarked(e){return x.sourceTranslatePForPerm(e,goExp,meta)}
		varList := rt.Map1(e.Vars().ToSeq(), func(v *PLogicalVarDecl) *LocalVarDecl { return x.LiftLogicalDecl(v) })
		switch res := goExp(e.AccessRes()).(type) {
		case *PredicateAccessPredicate:
			arg1 := goExp(e.Body())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewForPerm(varList, res.Loc(), arg1, p, i, errT) })
		case *FieldAccess:
			arg1 := goExp(e.Body())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewForPerm(varList, res, arg1, p, i, errT) })
		case *PredicateAccess:
			arg1 := goExp(e.Body())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewForPerm(varList, res, arg1, p, i, errT) })
		case *MagicWand:
			arg1 := goExp(e.Body())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewForPerm(varList, res, arg1, p, i, errT) })
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Internal Error: Unexpectedly found %s in forperm", rt.Str(res))))
		}
	case *POldExp:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateOld(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source POldExp translator"})};return result}
		ee := goExp(e.E().Inner())
		if e.Label().IsDefined() {
			label := e.Label().Get()
			name := label.Inner().Fold(func(r *PReserved) string { return rt.As[PKeyword](r.Rs()).Keyword() }, func(i1 *PIdnRef) string { return i1.Name() })
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewLabelledOld(ee, name, p, i, errT) })
		}
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewOld(ee, p, i, errT) })
	case *PCondExp:
		arg1 := goExp(e.Cond())
		arg2 := goExp(e.Thn())
		arg3 := goExp(e.Els())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewCondExp(arg1, arg2, arg3, p, i, errT) })
	case *PCurPerm:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateCurrentPerm(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PCurPerm translator"})};return result}
		switch res := goExp(e.Res().Inner()).(type) {
		case *PredicateAccessPredicate:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewCurrentPerm(res.Loc(), p, i, errT) })
		case *FieldAccess:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewCurrentPerm(res, p, i, errT) })
		case *PredicateAccess:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewCurrentPerm(res, p, i, errT) })
		case *MagicWand:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewCurrentPerm(res, p, i, errT) })
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Unexpectedly found %s", rt.Str(res))))
		}
	case *PNoPerm:
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewNoPerm(p, i, errT) })
	case *PFullPerm:
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewFullPerm(p, i, errT) })
	case *PWildcard:
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewWildcardPerm(p, i, errT) })
	case *PEpsilon:
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEpsilonPerm(p, i, errT) })
	case *PAccPred:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateAccessPredicate(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred translator"})};return result}
		var permExp rt.Option[Exp]
		if e.PermExp().IsDefined() {
			permExp = rt.Some(goExp(e.PermExp().Get()))
		}
		switch loc := goExp(e.Loc()).(type) {
		case *FieldAccess:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewFieldAccessPredicate(loc, permExp, p, i, errT) })
		case *PredicateAccess:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPredicateAccessPredicate(loc, permExp, p, i, errT) })
		case *PredicateAccessPredicate:
			arg1 := rt.As[*PredicateAccess](loc.Loc())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPredicateAccessPredicate(arg1, permExp, p, i, errT) })
		}
		panic(rt.NewRuntimeException("unexpected location"))
	case *PEmptySeq:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateEmptyCollection(e,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySeq translator"})};return result}
		arg1 := x.Ttyp(rt.As[*PSeqType](pexp.Typ()).ElementType().Inner())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEmptySeq(arg1, p, i, errT) })
	case *PExplicitSeq:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateExplicitCollection(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitSeq translator"})};return result}
		arg1 := rt.Map1(e.CallArgs().Inner().ToSeq(), func(a PExp) Exp { return goExp(a) })
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewExplicitSeq(arg1, p, i, errT) })
	case *PRangeSeq:
        if sourcePProgramMarked(x.program){if _,k:=sourceParserOpFields(e);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source RangeSeq translator owner"})}}
		arg1 := goExp(e.Low())
		arg2 := goExp(e.High())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { if sourcePProgramMarked(x.program){return sourceMarkDerivedCollection(NewRangeSeq(arg1, arg2, p, i, errT))};return NewRangeSeq(arg1, arg2, p, i, errT) })
	case *PLookup:
        if sourcePProgramMarked(x.program){v,k:=sourceTranslateCollectionAccess(e,goExp,meta);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PLookup translator"})};return v}
		switch e.Base().Typ().(type) {
		case *PSeqType:
			arg1 := goExp(e.Base())
			arg2 := goExp(e.Idx())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqIndex(arg1, arg2, p, i, errT) })
		case *PMapType:
			arg1 := goExp(e.Base())
			arg2 := goExp(e.Idx())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMapLookup(arg1, arg2, p, i, errT) })
		}
		panic(rt.NewRuntimeException(fmt.Sprintf("unexpected type %s", rt.Str(e.Base().Typ()))))
	case *PSeqSlice:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateSeqSlice(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source SeqSlice translator"})};return result}
		es := goExp(e.Seq())
		ss := es
		if e.E().IsDefined() {
			end := goExp(e.E().Get())
			ss = attachMeta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqTake(es, end, p, i, errT) }, pos, info, NoTrafos)
		}
		if e.S().IsDefined() {
			start := goExp(e.S().Get())
			return attachMeta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqDrop(ss, start, p, i, errT) }, pos, info, NoTrafos)
		}
		return ss
	case *PUpdate:
        if sourcePProgramMarked(x.program){v,k:=sourceTranslateCollectionAccess(e,goExp,meta);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PUpdate translator"})};return v}
		switch e.Base().Typ().(type) {
		case *PSeqType:
			arg1 := goExp(e.Base())
			arg2 := goExp(e.Key())
			arg3 := goExp(e.Value())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqUpdate(arg1, arg2, arg3, p, i, errT) })
		case *PMapType:
			arg1 := goExp(e.Base())
			arg2 := goExp(e.Key())
			arg3 := goExp(e.Value())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMapUpdate(arg1, arg2, arg3, p, i, errT) })
		}
		panic(rt.NewRuntimeException(fmt.Sprintf("unexpected type %s", rt.Str(e.Base().Typ()))))
	case *PSize:
        if sourcePProgramMarked(x.program){v,k:=sourceTranslateCollectionAccess(e,goExp,meta);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PSize translator"})};return v}
		switch e.Seq().Typ().(type) {
		case *PSeqType:
			arg1 := goExp(e.Seq())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqLength(arg1, p, i, errT) })
		case *PMapType:
			arg1 := goExp(e.Seq())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMapCardinality(arg1, p, i, errT) })
		case *PSetType, *PMultisetType:
			arg1 := goExp(e.Seq())
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetCardinality(arg1, p, i, errT) })
		}
		panic(rt.NewRuntimeException(fmt.Sprintf("unexpected type %s", rt.Str(e.Seq().Typ()))))
	case *PEmptySet:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateEmptyCollection(e,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptySet translator"})};return result}
		arg1 := x.Ttyp(rt.As[*PSetType](pexp.Typ()).ElementType().Inner())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEmptySet(arg1, p, i, errT) })
	case *PExplicitSet:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateExplicitCollection(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitSet translator"})};return result}
		arg1 := rt.Map1(e.CallArgs().Inner().ToSeq(), func(a PExp) Exp { return goExp(a) })
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewExplicitSet(arg1, p, i, errT) })
	case *PEmptyMultiset:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateEmptyCollection(e,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMultiset translator"})};return result}
		arg1 := x.Ttyp(rt.As[*PMultisetType](pexp.Typ()).ElementType().Inner())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEmptyMultiset(arg1, p, i, errT) })
	case *PExplicitMultiset:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateExplicitCollection(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitMultiset translator"})};return result}
		arg1 := rt.Map1(e.CallArgs().Inner().ToSeq(), func(a PExp) Exp { return goExp(a) })
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewExplicitMultiset(arg1, p, i, errT) })
	case *PEmptyMap:
        if sourcePProgramMarked(x.program){result,known:=x.sourceTranslateEmptyCollection(e,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PEmptyMap translator"})};return result}
		arg1 := x.Ttyp(rt.As[*PMapType](pexp.Typ()).KeyType())
		arg2 := x.Ttyp(rt.As[*PMapType](pexp.Typ()).ValueType())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEmptyMap(arg1, arg2, p, i, errT) })
	case *PExplicitMap:
        if sourcePProgramMarked(x.program){result,known:=sourceTranslateExplicitCollection(e,goExp,meta);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PExplicitMap translator"})};return result}
		arg1 := rt.Map1(e.CallArgs().Inner().ToSeq(), func(a *PMaplet) Exp { return goExp(a) })
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewExplicitMap(arg1, p, i, errT) })
	case *PMaplet:
        if sourcePProgramMarked(x.program){if _,k:=sourceParserOpFields(e);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Maplet translator owner"})}}
		arg1 := goExp(e.Key())
		arg2 := goExp(e.Value())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { if sourcePProgramMarked(x.program){return sourceMarkDerivedCollection(NewMaplet(arg1, arg2, p, i, errT))};return NewMaplet(arg1, arg2, p, i, errT) })
	case *PMapDomain:
        if sourcePProgramMarked(x.program){if _,k:=sourceParserOpFields(e);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapDomain translator owner"})}}
		arg1 := goExp(e.Base().Inner())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { if sourcePProgramMarked(x.program){return sourceMarkDerivedCollection(NewMapDomain(arg1, p, i, errT))};return NewMapDomain(arg1, p, i, errT) })
	case *PMapRange:
        if sourcePProgramMarked(x.program){if _,k:=sourceParserOpFields(e);!k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapRange translator owner"})}}
		arg1 := goExp(e.Base().Inner())
		return meta(func(p Position, i Info, errT ErrorTrafo) Exp { if sourcePProgramMarked(x.program){return sourceMarkDerivedCollection(NewMapRange(arg1, p, i, errT))};return NewMapRange(arg1, p, i, errT) })
	case PExtender:
        var exp Exp
        if sourcePProgramMarked(x.program){
            var known bool
            switch d:=e.(type){
            case PDecreasesClause:exp,known=sourceTranslatePDecreases(x,d)
            case *PPredicateInstance:exp,known=sourceTranslatePPredicateInstance(x,d)
            default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed extension translator"})
            }
            if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed extension translator callback"})}
        }else{exp=e.TranslateExp(x)}
		if x.attachDependencyAnalysisInfo {
            if sourcePProgramMarked(x.program){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed extension dependency metadata"})}
			return rt.As[Exp](exp.WithMeta(rt.T3[Position, Info, ErrorTrafo](exp.Pos(), MakeInfoPair.Apply(DependencyAnalysisSourceInfoObj.CreateAnalysisSourceInfo(exp), exp.Info()), exp.ErrT())))
		}
		return exp
	}
	panic(rt.NewMatchError(pexp))
}

// LiftPos is implicit def liftPos(node: Where): SourcePosition = Translator.liftWhere(node).
func (x *Translator) LiftPos(node Where) *SourcePosition { return TranslatorObj.LiftWhere(node) }

// translatorPos lifts a PExp position through Translator.LiftWhere.
func translatorPos(pexp PExp) Position {
	return TranslatorObj.LiftWhere(pexp)
}

// LiftAnyArgDecl is def liftAnyArgDecl(formal: PAnyFormalArgDecl) (takes a `PAnyFormalArgDecl` and turns it into a `AnyLocalVarDecl`).
func (x *Translator) LiftAnyArgDecl(formal PAnyFormalArgDecl) AnyLocalVarDecl {
	switch f := formal.(type) {
	case *PFormalArgDecl:
		return x.LiftArgDecl(f)
	case *PDomainFunctionArg:
        if f.sourceDomainArg!=nil{return x.sourceLiftDomainArg(f)}
		if f.Name().IsDefined() {
			return NewLocalVarDecl(f.Name().Get().Name(), x.Ttyp(f.Typ()), TranslatorObj.LiftWhere(f.Name().Get()), NoInfo, NoTrafos)
		}
		return NewUnnamedLocalVarDecl(x.Ttyp(f.Typ()), TranslatorObj.LiftWhere(f.Typ()), NoInfo, NoTrafos)
	}
	panic(rt.NewMatchError(formal))
}

// LiftArgDecl is def liftArgDecl(formal: PFormalArgDecl) (takes a `PFormalArgDecl` and turns it into a `LocalVarDecl`).
func (x *Translator) LiftArgDecl(formal *PFormalArgDecl) *LocalVarDecl {
	return NewLocalVarDecl(formal.Idndef().Name(), x.Ttyp(formal.Typ()), TranslatorObj.LiftWhere(formal.Idndef()), NewSourcePNodeInfo(formal), NoTrafos)
}

// LiftReturnDecl is def liftReturnDecl(formal: PFormalReturnDecl) (takes a `PFormalReturnDecl` and turns it into a `LocalVarDecl`).
func (x *Translator) LiftReturnDecl(formal *PFormalReturnDecl) *LocalVarDecl {
	return NewLocalVarDecl(formal.Idndef().Name(), x.Ttyp(formal.Typ()), TranslatorObj.LiftWhere(formal.Idndef()), NewSourcePNodeInfo(formal), NoTrafos)
}

// LiftLogicalDecl is def liftLogicalDecl(logical: PLogicalVarDecl) (takes a `PLogicalVarDecl` and turns it into a `LocalVarDecl`).
func (x *Translator) LiftLogicalDecl(logical *PLogicalVarDecl) *LocalVarDecl {
	return NewLocalVarDecl(logical.Idndef().Name(), x.Ttyp(logical.Typ()), TranslatorObj.LiftWhere(logical.Idndef()), NewSourcePNodeInfo(logical), NoTrafos)
}

// Ttyp is def ttyp(t: PType): Type (takes a `PType` and turns it into a `Type`).
func (x *Translator) Ttyp(t PType) Type {
    if x.sourceMembers!=nil{
        translated,known:=x.sourceTranslateType(t);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Translator.ttyp"})}
        return translated
    }
	switch v := t.(type) {
	case *PPrimitiv[*IntObjT]:
		return Int
	case *PPrimitiv[*BoolObjT]:
		return Bool
	case *PPrimitiv[*RefObjT]:
		return Ref
	case *PPrimitiv[*PermObjT]:
		return Perm
	case *PPrimitiv[*RationalObjT]:
		return Perm
	case *PSeqType:
		return NewSeqType(x.Ttyp(v.ElementType().Inner()))
	case *PSetType:
		return NewSetType(x.Ttyp(v.ElementType().Inner()))
	case *PMultisetType:
		return NewMultisetType(x.Ttyp(v.ElementType().Inner()))
	case *PMapType:
		return NewMapType(x.Ttyp(v.KeyType()), x.Ttyp(v.ValueType()))
	case *PDomainType:
		name := v.Domain()
		found, _ := x.memberLookup(name.Name())
		switch member := found.(type) {
		case *Domain:
			if member.Interpretations().IsDefined() {
				return NewBackendType(member.Name(), member.Interpretations().Get())
			}
			typVarMapping := rt.MapFromSeq(rt.Zip(member.TypVars(), rt.Map1(v.TypeArgs(), func(a PType) Type { return x.Ttyp(a) })))
			return DomainTypeObj.Apply(member, typVarMapping)
		case *Adt:
			typVarMapping := rt.MapFromSeq(rt.Zip(member.TypVars(), rt.Map1(v.TypeArgs(), func(a PType) Type { return x.Ttyp(a) })))
			return AdtTypeObj.Apply(member, typVarMapping)
		case nil:
			rt.Assert(len(v.TypeArgs()) == 0, func() string { return "assertion failed" })
			return NewTypeVar(name.Name()) // not a domain, i.e. it must be a type variable
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Did not expect member %s", rt.Str(member))))
		}
	case *PBoolWandType:
		return Wand
	case *PBoolPredicateType:
		return Bool
	case *PBoolImpureType:
		return Bool
	case PExtender:
		return v.TranslateType(x)
	case *PUnknown:
		panic(rt.NewRuntimeException("unknown type unexpected here"))
	case *PFunctionType:
		panic(rt.NewRuntimeException("unexpected use of internal typ"))
	}
	// a PPrimitiv whose keyword is none of the above: the inner match on name.rs fails
	if primitiv, ok := t.(interface{ Name() *PReserved }); ok {
		panic(rt.NewMatchError(primitiv.Name().Rs()))
	}
	panic(rt.NewMatchError(t))
}

// TranslatorObjT is the object Translator.
type TranslatorObjT struct{ _ byte }

// TranslatorObj is the singleton object Translator.
var TranslatorObj = &TranslatorObjT{}

// LiftWhere is implicit def liftWhere(node: Where): SourcePosition (takes a [[FastPositioned]] and turns it into a [[SourcePosition]]).
func (*TranslatorObjT) LiftWhere(node Where) *SourcePosition {
	pos := node.Pos()
	if begin, ok := pos.F1.(*FilePosition); ok {
		_, isFilePosition := pos.F2.(*FilePosition)
		rt.Assert(isFilePosition, func() string { return "assertion failed" })

		end := rt.As[*FilePosition](pos.F2)
		return NewSourcePosition(begin.File(), NewLineColumnPosition(begin.Line(), begin.Column()), rt.Some[HasLineColumn](NewLineColumnPosition(end.Line(), end.Column())))
	}
	return NewSourcePosition(nil, NewLineColumnPosition(0, 0), rt.None[HasLineColumn]())
}

// ToInfo is def toInfo(annotations: Seq[PAnnotation], node: PNode): Info.
func (*TranslatorObjT) ToInfo(annotations []*PAnnotation, node PNode) Info {
	if len(annotations) == 0 {
		return NoInfo
	}
	grouped := rt.GroupBy(annotations, func(a *PAnnotation) *PRawString { return a.Key() })
	entries := rt.Map1(grouped.Entries(), func(kv rt.Tuple2[*PRawString, []*PAnnotation]) rt.Tuple2[string, []string] {
		return rt.T2[string, []string](kv.F1.Str(), rt.FlatMap(kv.F2, func(a *PAnnotation) []string {
			return rt.Map1(a.Values().Inner().ToSeq(), func(s *PStringLiteral) string { return s.Str() })
		}))
	})
	return NewAnnotationInfo(rt.MapFromSeq(entries))
}
