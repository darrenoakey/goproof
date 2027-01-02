// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/standard/predicateinstance/PredicateInstanceASTExtension.scala

package silver

import (
	"gobra-direct/viper/rt"
)

// PredicateInstance is the case class PredicateInstance(p: String, args: Seq[Exp]) extends ExtensionExp.
type PredicateInstance struct {
	expBase
 sourceInstance *sourcePredicateInstanceOwner
	p    string
	args []Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewPredicateInstance(p string, args []Exp, pos Position, info Info, errT ErrorTrafo) *PredicateInstance {
	x := &PredicateInstance{p: p, args: args}
	x.pos, x.info, x.errT = pos, info, errT
	x.InitSelf(x)
	return x
}

func (*PredicateInstance) Is_ExtensionExp() {}
func (x *PredicateInstance) Pos() Position     { return x.pos }
func (x *PredicateInstance) Info() Info        { return x.info }
func (x *PredicateInstance) ErrT() ErrorTrafo  { return x.errT }
func (x *PredicateInstance) P() string      { return x.p }
func (x *PredicateInstance) Args() []Exp    { return x.args }

// ExtensionIsPure is override def extensionIsPure: Boolean = true.
func (*PredicateInstance) ExtensionIsPure() bool { return true }

// ExtensionSubnodes is override def extensionSubnodes: Seq[Node] = args.
func (x *PredicateInstance) ExtensionSubnodes() []Node { if x.sourceInstance!=nil{v,known:=sourcePredicateInstanceNodes(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateInstance Nodes"})};return v.Values()};return rt.Up[Node](x.args) }

// Typ is override def typ: Type = PredicateInstance.getType.
func (x *PredicateInstance) Typ() Type { if x.sourceInstance!=nil{if _,known:=sourcePredicateInstanceFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateInstance type owner"})};v,known:=sourcePredicateInstanceType();if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PredicateInstance type"})};return v};return PredicateInstanceObj.GetType() }

// VerifyExtExp is override def verifyExtExp(): VerificationResult = ???.
func (*PredicateInstance) VerifyExtExp() VerificationResult {
	panic(rt.NewNotImplementedError("an implementation is missing"))
}

// PrettyPrint is override def prettyPrint = text(p) <> parens(ssep(args map show, char(',') <> space)).
func (x *PredicateInstance) PrettyPrint() Cont {
	return ContCat(FastPrettyPrinter.Text(x.p), FastPrettyPrinter.Parens(FastPrettyPrinter.Ssep(rt.Map1(x.args, func(e Exp) Cont { return FastPrettyPrinter.Show(e) }), ContCat(FastPrettyPrinter.Char(','), FastPrettyPrinter.Space()))))
}

func (*PredicateInstance) ExtensionIsValidTrigger() bool     { return false }
func (*PredicateInstance) ExtensionIsForbiddenInTrigger() bool { return true }

// Check is override lazy val check: Seq[ConsistencyError] = args.flatMap(Consistency.checkPure).
func (x *PredicateInstance) Check() []*ConsistencyError {
 if x.sourceInstance!=nil{return sourcePredicateInstanceCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.FlatMap(x.args, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) })
	})
}

func (*PredicateInstance) ProductPrefix() string { return "PredicateInstance" }
func (x *PredicateInstance) ProductElements() []any { return []any{x.p, x.args} }
func (x *PredicateInstance) ConstructFrom(args []any) any {
 if x.sourceInstance!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"unqualified native source PredicateInstance copy"})}
	return NewPredicateInstance(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// PredicateInstanceObjT is the object PredicateInstance.
type PredicateInstanceObjT struct{ _ byte }

// PredicateInstanceObj is the singleton object PredicateInstance.
var PredicateInstanceObj = &PredicateInstanceObjT{}

// PredicateInstanceDomainName is val PredicateInstanceDomainName = "PredicateInstance".
func (*PredicateInstanceObjT) PredicateInstanceDomainName() string { return "PredicateInstance" }

// GetType is def getType: Type = DomainType(PredicateInstanceDomainName, Map[TypeVar, Type]())(Nil).
func (o *PredicateInstanceObjT) GetType() Type {
	return NewDomainType(o.PredicateInstanceDomainName(), rt.EmptyMap[*TypeVar, Type](), nil)
}
