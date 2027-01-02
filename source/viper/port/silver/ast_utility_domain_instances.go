// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/DomainInstances.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// TODO:
//   - Removed commented code
//   - Decompose/tidy up method findNecessaryTypeInstances
//   - Mark all internal methods as private -> easier for users to find the potentially useful ones
//   - Add high-level comments describing how the ground instances are computed
type DomainInstancesT struct{ _ byte }

var DomainInstances = &DomainInstancesT{}

func (o *DomainInstancesT) GetInstanceMembers(p *Program, dt *DomainType) ([]*DomainFunc, []DomainAxiom) {
	domain := p.FindDomain(dt.DomainName())
	grounded := func(n Node) bool { return o.CollectGroundTypes(n, p).SubsetOf(p.GroundTypeInstances()) }

	functions := rt.Distinct(rt.Filter(
		rt.Map1(domain.Functions(), func(f *DomainFunc) *DomainFunc { return o.Substitute(f, dt.TypVarsMap(), p) }),
		func(f *DomainFunc) bool { return grounded(f) }))
	axioms := rt.Distinct(rt.Filter(
		rt.Map1(domain.Axioms(), func(a DomainAxiom) DomainAxiom { return o.Substitute(a, dt.TypVarsMap(), p) }),
		func(a DomainAxiom) bool { return grounded(a) }))

	return functions, axioms
}

// domainInstancesConcrete is m.values.forall(_.isConcrete).
func domainInstancesConcrete(m rt.Map[*TypeVar, Type]) bool { return rt.Forall(m.Values(), Type.IsConcrete) }

func (*DomainInstancesT) CollectGroundTypes(n Node, p *Program) rt.Set[Type] {
	return rt.SetOf(Node_DeepCollect(n, func(n Node) (Type, bool) {
		switch x := n.(type) {
		case Type:
			return x, x.IsConcrete()
		case *DomainFuncApp:
			if domainInstancesConcrete(x.TypVarMap()) {
				return NewDomainType(x.DomainName(), x.TypVarMap(), p.FindDomain(x.DomainName()).TypVars()), true
			}
		}
		return nil, false
	})...)
}

// /////////////////////////////////////////////////////////////////////////////////////////
// Classes for generic type ground instances
type GroundTypeInstance interface{ Is_GroundTypeInstance() }

type TypeInstance struct {
	domain    *Domain
	arguments []GroundTypeInstance
}

func NewTypeInstance(domain *Domain, arguments []GroundTypeInstance) *TypeInstance {
	return &TypeInstance{domain, arguments}
}

func (*TypeInstance) Is_GroundTypeInstance()            {}
func (x *TypeInstance) Domain() *Domain                 { return x.domain }
func (x *TypeInstance) Arguments() []GroundTypeInstance { return x.arguments }
func (*TypeInstance) ProductPrefix() string             { return "TypeInstance" }
func (x *TypeInstance) ProductElements() []any          { return []any{x.domain, x.arguments} }

type AtomicTypeInstance struct{ t Type }

func NewAtomicTypeInstance(t Type) *AtomicTypeInstance { return &AtomicTypeInstance{t} }

func (*AtomicTypeInstance) Is_GroundTypeInstance()   {}
func (x *AtomicTypeInstance) T() Type                { return x.t }
func (*AtomicTypeInstance) ProductPrefix() string    { return "AtomicTypeInstance" }
func (x *AtomicTypeInstance) ProductElements() []any { return []any{x.t} }

type DomainParameter struct {
	d  *Domain
	tv *TypeVar
}

func NewDomainParameter(d *Domain, tv *TypeVar) *DomainParameter {
	rt.Assert(rt.Contains(d.TypVars(), tv), nil)
	return &DomainParameter{d, tv}
}

func (x *DomainParameter) D() *Domain             { return x.d }
func (x *DomainParameter) Tv() *TypeVar           { return x.tv }
func (x *DomainParameter) String() string         { return x.d.Name() + "[" + x.tv.Name() + "]" }
func (*DomainParameter) ProductPrefix() string    { return "DomainParameter" }
func (x *DomainParameter) ProductElements() []any { return []any{x.d, x.tv} }

type DomainParameterDependency struct {
	domainParameter *DomainParameter
	depth           int
}

func NewDomainParameterDependency(domainParameter *DomainParameter, depth int) *DomainParameterDependency {
	return &DomainParameterDependency{domainParameter, depth}
}

func (x *DomainParameterDependency) DomainParameter() *DomainParameter { return x.domainParameter }
func (x *DomainParameterDependency) Depth() int                        { return x.depth }
func (*DomainParameterDependency) ProductPrefix() string               { return "DomainParameterDependency" }
func (x *DomainParameterDependency) ProductElements() []any {
	return []any{x.domainParameter, x.depth}
}

// domainInstancesTryUnify is the local def tryUnify of findNecessaryTypeInstances.
func domainInstancesTryUnify(t1 Type, t2 Type, s rt.Map[*TypeVar, Type]) rt.Option[rt.Map[*TypeVar, Type]] {
	rt.Assert(t2.IsConcrete(), nil)
	none := rt.None[rt.Map[*TypeVar, Type]]()
	if tv, ok := t1.(*TypeVar); ok {
		if bound, ok := s.Lookup(tv); ok {
			if rt.Equal(bound, t2) {
				return rt.Some(s)
			}
			return none
		}
		return rt.Some(s.Updated(tv, t2))
	}
	gt1, ok1 := t1.(GenericType)
	gt2, ok2 := t2.(GenericType)
	if ok1 && ok2 {
		if gt1.GenericName() == gt2.GenericName() {
			return domainInstancesTryUnifys(gt1.TypeArguments(), gt2.TypeArguments(), s)
		}
		return none
	}
	if rt.Equal(t1, t2) {
		return rt.Some(s)
	}
	return none
}

// domainInstancesTryUnifys is the local def tryUnifys of findNecessaryTypeInstances.
func domainInstancesTryUnifys(ts1 []Type, ts2 []Type, s rt.Map[*TypeVar, Type]) rt.Option[rt.Map[*TypeVar, Type]] {
	rt.Assert(len(ts1) == len(ts2), nil)
	ss := rt.Some(s)
	for i := range ts1 {
		sss, ok := ss.Unpack()
		if !ok {
			return ss
		}
		ss = domainInstancesTryUnify(ts1[i], ts2[i], sss)
	}
	return ss
}

func (o *DomainInstancesT) FindNecessaryTypeInstances(p *Program, tcThreshold int) rt.Set[Type] {
    if ScopedSourceProgramMarked(p){panic(SourceAnnotationInfoUnavailable{Stage:"source DomainInstances native entry held"})}
	type appInAxiom = rt.Tuple2[*DomainFuncApp, DomainAxiom]
	domainFunctionAxiomMap := rt.GroupBy(
		rt.FlatMap(p.Domains(), func(d *Domain) []appInAxiom {
			return rt.FlatMap(d.Axioms(), func(a DomainAxiom) []appInAxiom {
				return Node_DeepCollect(a.Exp(), func(n Node) (appInAxiom, bool) {
					dfa, ok := n.(*DomainFuncApp)
					return rt.T2(dfa, a), ok
				})
			})
		}),
		func(pair appInAxiom) string { return pair.F1.Funcname() })

	// Skip ground types and ground function applications that were already seen
	seenGroundTypes := rt.NewMutSet[Type]()
	seenGroundDFAs := rt.NewMutSet[rt.Tuple3[string, string, rt.Map[*TypeVar, Type]]]()
	allGroundDFAs := rt.NewBuffer[*DomainFuncApp]()
	directGroundTypes := rt.NewMutSet[Type]()

	Node_Visit(p, func(n Node) (struct{}, bool) {
		switch x := n.(type) {
		case Type:
			if !x.IsConcrete() {
				return struct{}{}, false
			}
			if seenGroundTypes.Add(x) {
				directGroundTypes.AddAll(o.DownClosureGround(x).ToSeq())
			}
			return struct{}{}, true
		case *DomainFuncApp:
			if !domainInstancesConcrete(x.TypVarMap()) {
				return struct{}{}, false
			}
			if seenGroundDFAs.Add(rt.T3(x.Funcname(), x.DomainName(), x.TypVarMap())) {
				allGroundDFAs.Append(x)
				d := p.FindDomain(rt.As[*DomainFunc](x.Func()(p)).DomainName())
				directGroundTypes.AddAll(o.DownClosureGround(DomainTypeObj.Apply(d, x.TypVarMap())).ToSeq())
			}
			return struct{}{}, true
		}
		return struct{}{}, false
	})

	complete := func(ts rt.Map[*TypeVar, Type], tvs []*TypeVar) rt.Map[*TypeVar, Type] {
		return rt.MapOf(rt.Map1(tvs, func(tv *TypeVar) rt.Tuple2[*TypeVar, Type] {
			return rt.T2(tv, ts.GetOrElse(tv, ProgramObj.DefaultType))
		})...)
	}

	tryUnifyWithDefault := func(tvs []*TypeVar, ts1 []Type, ts2 []Type) rt.Option[rt.Map[*TypeVar, Type]] {
		return domainInstancesTryUnifys(ts1, ts2, rt.EmptyMap[*TypeVar, Type]()).Map(func(s rt.Map[*TypeVar, Type]) rt.Map[*TypeVar, Type] {
			return complete(s, tvs)
		})
	}

	gtis := rt.FlatMap(allGroundDFAs.ToSeq(), func(dfa *DomainFuncApp) []Type {
		ps := domainFunctionAxiomMap.GetOrElse(dfa.Funcname(), func() []appInAxiom { return nil })
		return rt.FlatMap(ps, func(pair appInAxiom) []Type {
			d2 := p.FindDomain(dfa.DomainName())
			tvs := d2.TypVars()
			axDom := p.FindDomain(pair.F2.DomainName())
			axTvs := axDom.TypVars()
			argumentsOf := func(app *DomainFuncApp) []Type {
				return rt.Map1(tvs, func(tv *TypeVar) Type { return app.TypVarMap().Get(tv).Get() })
			}
			if ts, ok := tryUnifyWithDefault(axTvs, argumentsOf(pair.F1), argumentsOf(dfa)).Unpack(); ok {
				return []Type{NewDomainType(pair.F2.DomainName(), ts, axTvs)}
			}
			return nil
		})
	})

	allDirectGroundTypes := directGroundTypes.ToSet()
	allDirectGroundTypes = allDirectGroundTypes.PlusAll(rt.FlatMap(gtis, func(t Type) []Type { return o.DownClosureGround(t).ToSeq() }))

	// The result of collectTypes for each domain
	domainTypes := rt.NewMutMap[string, rt.Set[Type]]()

	todo := rt.NewBuffer[TypeCoordinate]()
	done := rt.NewMutSet[TypeCoordinate]()
	tcLuggage := rt.NewMutMap[TypeCoordinate, rt.Map[*TypeVar, int]]()

	inTodo := func(tc TypeCoordinate) bool { return rt.Contains(todo.ToSeq(), tc) }

	var recursiveBottomUpEnqueue func(tc TypeCoordinate)
	recursiveBottomUpEnqueue = func(tc TypeCoordinate) {
		if done.Add(tc) {
			rt.Assert(!inTodo(tc), nil)
			for _, stc := range tc.SubTCs().ToSeq() {
				if !inTodo(stc) {
					recursiveBottomUpEnqueue(stc)
				}
			}
			rt.Assert(!inTodo(tc), nil)
			todo.Append(tc)
		}
	}

	for _, gt := range allDirectGroundTypes.ToSeq() {
		tc := o.MakeTypeCoordinate(gt)
		recursiveBottomUpEnqueue(tc)
		if !tcLuggage.Contains(tc) {
			luggage := rt.EmptyMap[*TypeVar, int]()
			if dt, ok := gt.(*DomainType); ok {
				for _, tv := range dt.TypeParameters() {
					luggage = luggage.Updated(tv, 0)
				}
			}
			tcLuggage.Put(tc, luggage)
		}
	}

	for todo.NonEmpty() {
		tc := todo.Dequeue()
		rt.Assert(done.Contains(tc), nil)
		rt.Assert(tcLuggage.Contains(tc), nil)
		ntcs := rt.NewMutSet[TypeCoordinate]()
		switch x := tc.(type) {
		case *AtomicTypeCoordinate:
		case GenericInstanceTypeCoordinate:
			rt.Assert(rt.Forall(x.Args(), done.Contains), nil)

			var types rt.Set[Type]
			if ditc, ok := x.(*DomainInstanceTypeCoordinate); ok {
				types = domainTypes.GetOrElseUpdate(ditc.Dt().DomainName(), func() rt.Set[Type] { return ditc.CollectTypes(p) })
			} else {
				types = x.CollectTypes(p)
			}
			types.Foreach(func(t Type) {
				tc2 := o.MakeTypeCoordinate(t.Substitute(x.TypeSubstitution()))
				if done.Contains(tc2) {
					return
				}
				tc2InflationMap := rt.EmptyMap[*TypeVar, int]()
				if dt2, ok := t.(*DomainType); ok {
					tc2InflationMap = dt2.TypVarsMap().MapValues(func(t2 Type) int {
						inflation := 0
						o.GetFTVDepths(t2).Foreach(func(ftv *TypeVar, d int) {
							inflation = max(inflation, d+tcLuggage.Apply(tc).Apply(ftv))
						})
						return inflation
					})
				}
				if rt.Forall(tc2InflationMap.Values(), func(d int) bool { return d <= tcThreshold }) {
					if !tcLuggage.Contains(tc2) {
						tcLuggage.Put(tc2, tc2InflationMap)
					} else {
						old := tcLuggage.Apply(tc2)
						luggage := old
						tc2InflationMap.Foreach(func(tv *TypeVar, d int) {
							luggage = luggage.Updated(tv, d+old.GetOrElse(tv, func() int { return 0 }))
						})
						tcLuggage.Put(tc2, luggage)
					}
					rt.Assert(tcLuggage.Contains(tc2), nil)
					ntcs.Add(tc2)
				}
			})
		default:
			panic(rt.NewMatchError(tc))
		}
		for _, ntc := range ntcs.ToSeq() {
			rt.Assert(ntc.SubTCs().Forall(func(tc TypeCoordinate) bool { return done.Contains(tc) || ntcs.Contains(tc) }), nil)
			recursiveBottomUpEnqueue(ntc)
		}
	}

	return done.ToSet().Map(TypeCoordinate.T)
}

func (o *DomainInstancesT) Substitute[A Node](e A, s rt.Map[*TypeVar, Type], p *Program) A {
	return rt.As[A](e.Transform(func(n Node) (Node, bool) {
		switch x := n.(type) {
		case *DomainFuncApp:
			ts2 := x.TypVarMap().MapValues(func(t Type) Type { return o.Substitute(t, s, p) })
			argss := rt.Map1(x.Args(), func(a Exp) Exp { return o.Substitute(a, s, p) })
			return DomainFuncAppObj.Apply(rt.As[*DomainFunc](x.Func()(p)), argss, ts2, x.Pos(), x.Info(), NoTrafos), true
		case *LocalVar:
			return NewLocalVar(x.Name(), o.Substitute(x.Typ(), s, p), x.Pos(), x.Info(), NoTrafos), true
		case Type:
			return x.Substitute(s), true
		}
		return nil, false
	}, Traverse.Innermost()))
}

func (o *DomainInstancesT) ShowInstanceMembers(p *Program) {
	fmt.Println("================== Domain instances")
	for _, ti := range p.GroundTypeInstances().ToSeq() {
		dt, ok := ti.(*DomainType)
		if !ok {
			continue
		}
		fmt.Println("Members for Domain type " + rt.Str(dt))
		domain := p.FindDomain(dt.DomainName())
		fs, as := o.GetInstanceMembers(p, dt)
		for _, f := range fs {
			fmt.Println("   " + rt.Str(f))
		}
		for _, a := range as {
			fmt.Println("   " + rt.Str(a))
		}
		for _, rf := range domain.Functions() {
			if rt.Forall(fs, func(ff *DomainFunc) bool { return ff.Name() != rf.Name() }) {
				fmt.Println("   Rejected " + rt.Str(o.Substitute(rf, dt.TypVarsMap(), p)))
			}
		}
		for _, ra := range domain.Axioms() {
			rejected := true
			if a, ok := ra.(*NamedDomainAxiom); ok {
				rejected = rt.Forall(as, func(aa DomainAxiom) bool {
					named, ok := aa.(*NamedDomainAxiom)
					return !ok || named.Name() != a.Name()
				})
			}
			if rejected {
				fmt.Println("   Rejected " + rt.Str(o.Substitute(ra, dt.TypVarsMap(), p)))
			}
		}
	}
	fmt.Println("================== Domain instances done")
	allTypes := o.CollectGroundTypes(p, p)
	for _, t := range allTypes.ToSeq() {
		fmt.Println(rt.Str(t))
	}
}

func (o *DomainInstancesT) GetFTVDepths(t Type) rt.Map[*TypeVar, int] {
	inc := func(d int) int { return d + 1 }
	switch x := t.(type) {
	case *DomainType:
		out := rt.EmptyMap[*TypeVar, int]()
		for _, t := range x.TypVarsMap().Values() {
			out = out.PlusPlus(o.GetFTVDepths(t).MapValues(inc))
		}
		return out
	case CollectionType:
		return o.GetFTVDepths(x.ElementType()).MapValues(inc)
	case *MapType:
		out := o.GetFTVDepths(x.KeyType()).MapValues(inc)
		o.GetFTVDepths(x.ValueType()).MapValues(inc).Foreach(func(t2 *TypeVar, d int) {
			out = out.Updated(t2, max(d, out.GetOrElse(t2, func() int { return d })))
		})
		return out
	case *TypeVar:
		return rt.MapOf(rt.T2(x, 0))
	case BuiltInType:
		return rt.EmptyMap[*TypeVar, int]()
	}
	panic(rt.NewMatchError(t))
}

func (*DomainInstancesT) Down1Types(t Type) rt.Set[Type] {
	switch x := t.(type) {
	case *DomainType:
		return rt.SetOf(x.TypVarsMap().Values()...)
	case CollectionType:
		return rt.SetOf(x.ElementType())
	case *MapType:
		return rt.SetOf(x.KeyType(), x.ValueType())
	case BuiltInType, *TypeVar:
		return rt.EmptySet[Type]()
	}
	panic(rt.NewMatchError(t))
}

func (o *DomainInstancesT) DownClosure(t Type) rt.Set[Type] {
	return rt.SetOf(t).Union(o.Down1Types(t).FlatMap(func(t Type) []Type { return o.DownClosure(t).ToSeq() }))
}

func (o *DomainInstancesT) DownClosureGround(t Type) rt.Set[Type] {
	self := rt.EmptySet[Type]()
	if t.IsConcrete() {
		self = rt.SetOf(t)
	}
	return self.Union(o.Down1Types(t).FlatMap(func(t Type) []Type { return o.DownClosure(t).ToSeq() }))
}

func (o *DomainInstancesT) CollectDomainTypes(n Node, p *Program) rt.Set[Type] {
	return rt.SetOf(rt.Flatten(Node_ShallowCollect(n, func(n Node) ([]Type, bool) {
		switch x := n.(type) {
		case Type:
			return o.DownClosure(x).ToSeq(), true
		case *DomainFuncApp:
			// Given a domain function application, we collect the following types:
			//   - return type of the function application
			//   - domain that the applied function belongs to
			//   - from the provided function arguments
			//   - from the type variable map used for the application
			d := p.FindDomain(x.DomainName())
			m := rt.MapOf(rt.Map1(d.TypVars(), func(t *TypeVar) rt.Tuple2[*TypeVar, Type] {
				return rt.T2(t, x.TypVarMap().GetOrElse(t, ProgramObj.DefaultType))
			})...)
			dt := DomainTypeObj.Apply(d, m)
			return rt.Concat(
				[]Type{x.Typ(), dt},
				rt.FlatMap(x.Args(), func(a Exp) []Type { return o.CollectDomainTypes(a, p).ToSeq() }),
				rt.FlatMap(x.TypVarMap().Values(), func(t Type) []Type { return o.CollectDomainTypes(t, p).ToSeq() })), true
		}
		return nil, false
	}))...)
}

func (o *DomainInstancesT) MakeTypeCoordinate(t Type) TypeCoordinate {
	switch x := t.(type) {
	case CollectionType:
		return NewCollectionTypeCoordinate(x, o.MakeTypeCoordinate(x.ElementType()))
	case *MapType:
		return NewMapTypeCoordinate(x, o.MakeTypeCoordinate(x.KeyType()), o.MakeTypeCoordinate(x.ValueType()))
	case BuiltInType:
		return NewAtomicTypeCoordinate(x)
	case *DomainType:
		return NewDomainInstanceTypeCoordinate(x, rt.Map1(x.TypeParameters(), func(tv *TypeVar) TypeCoordinate {
			return o.MakeTypeCoordinate(x.TypVarsMap().Apply(tv))
		}))
	case *TypeVar:
		panic(rt.NewException("Internal error in type system - unexpected non-ground type <" + rt.Str(t) + ">"))
	}
	panic(rt.NewMatchError(t))
}

type TypeCoordinate interface {
	Is_TypeCoordinate()
	T() Type
	SubTCs() rt.Set[TypeCoordinate]
	String() string
}

type TypeCoordinateBase struct{ t Type;sourceCoordinate *sourceDomainCoordinateOwner }

func (b *TypeCoordinateBase) initTypeCoordinate(t Type) {
	b.t = t
	rt.Require(t.IsConcrete(), nil)
}

func (*TypeCoordinateBase) Is_TypeCoordinate() {}
func (b *TypeCoordinateBase) T() Type { b.requireSourceCoordinate();return b.t }
func (b *TypeCoordinateBase) String() string { b.requireOrdinaryCoordinate();return rt.Str(b.t) }

type CollectionClass struct{ _ byte }

func NewCollectionClass() *CollectionClass { return &CollectionClass{} }

type CollectionClassObjT struct {
	rt.Enumeration
    sourceClass *sourceCollectionClassOwner
    sourceClassNativeAccessed bool
	seq, set, multiset *rt.EnumValue
}

var CollectionClassObj = newCollectionClassObjT()

func newCollectionClassObjT() *CollectionClassObjT {
	x := &CollectionClassObjT{}
	x.seq = x.Enumeration.NewValue("Seq")
	x.set = x.Enumeration.NewValue("Set")
	x.multiset = x.Enumeration.NewValue("Multiset")
	return x
}

func (x *CollectionClassObjT) Seq() *rt.EnumValue { x.requireOrdinaryCollectionClass();return x.seq }
func (x *CollectionClassObjT) Set() *rt.EnumValue { x.requireOrdinaryCollectionClass();return x.set }
func (x *CollectionClassObjT) Multiset() *rt.EnumValue { x.requireOrdinaryCollectionClass();return x.multiset }

func (x *CollectionClassObjT) MakeCT(cc *rt.EnumValue, et Type) CollectionType {
    x.requireOrdinaryCollectionClass()
	switch cc {
	case x.set:
		return NewSetType(et)
	case x.seq:
		return NewSeqType(et)
	case x.multiset:
		return NewMultisetType(et)
	}
	panic(rt.NewMatchError(cc))
}

func (x *CollectionClassObjT) GetCC(ct CollectionType) *rt.EnumValue {
    x.requireOrdinaryCollectionClass()
	switch ct.(type) {
	case *SetType:
		return x.set
	case *MultisetType:
		return x.multiset
	case *SeqType:
		return x.seq
	}
	panic(rt.NewMatchError(ct))
}

func (x *CollectionClassObjT) CcName(cc *rt.EnumValue) string {
    x.requireOrdinaryCollectionClass()
	switch cc {
	case x.set:
		return "Set"
	case x.multiset:
		return "Multiset"
	case x.seq:
		return "Seq"
	}
	panic(rt.NewMatchError(cc))
}

type AtomicTypeCoordinate struct {
	TypeCoordinateBase
	bit BuiltInType
}

func NewAtomicTypeCoordinate(bit BuiltInType) *AtomicTypeCoordinate {
	x := &AtomicTypeCoordinate{bit: bit}
	x.initTypeCoordinate(bit)
	return x
}

func (x *AtomicTypeCoordinate) Bit() BuiltInType { x.requireSourceCoordinate();return x.bit }
func (x *AtomicTypeCoordinate) SubTCs() rt.Set[TypeCoordinate] { x.requireOrdinaryCoordinate();return rt.EmptySet[TypeCoordinate]() }
func (*AtomicTypeCoordinate) ProductPrefix() string    { return "AtomicTypeCoordinate" }
func (x *AtomicTypeCoordinate) ProductElements() []any { x.requireOrdinaryCoordinate();return []any{x.bit} }

type GenericInstanceTypeCoordinate interface {
	TypeCoordinate
	Is_GenericInstanceTypeCoordinate()
	Gname() string
	Args() []TypeCoordinate
	Gt() GenericType
	TypeSubstitution() rt.Map[*TypeVar, Type]
	CollectTypes(p *Program) rt.Set[Type]
}

type GenericInstanceTypeCoordinateBase struct {
	TypeCoordinateBase
	gname string
	args  []TypeCoordinate
	gt    GenericType
}

func (b *GenericInstanceTypeCoordinateBase) initGenericInstanceTypeCoordinate(gname string, args []TypeCoordinate, gt GenericType) {
	b.initTypeCoordinate(gt)
	b.gname, b.args, b.gt = gname, args, gt
}

func (*GenericInstanceTypeCoordinateBase) Is_GenericInstanceTypeCoordinate() {}
func (b *GenericInstanceTypeCoordinateBase) Gname() string { b.requireSourceCoordinate();return b.gname }
func (b *GenericInstanceTypeCoordinateBase) Args() []TypeCoordinate { b.requireOrdinaryCoordinate();return b.args }
func (b *GenericInstanceTypeCoordinateBase) Gt() GenericType { b.requireSourceCoordinate();return b.gt }
func (b *GenericInstanceTypeCoordinateBase) SubTCs() rt.Set[TypeCoordinate] { b.requireOrdinaryCoordinate();return rt.SetOf(b.args...) }

// Equals is the case class equality, which all subclasses inherit unchanged.
func (b *GenericInstanceTypeCoordinateBase) Equals(other any) bool {
    b.requireOrdinaryCoordinate();sourceDomainCoordinateNativeGuard(other)
	o, ok := other.(GenericInstanceTypeCoordinate)
	return ok && b.gname == o.Gname() && rt.Equal(b.args, o.Args())
}
func (b *GenericInstanceTypeCoordinateBase) HashCode() int32 { b.requireOrdinaryCoordinate();return rt.ProductHash(b) }
func (*GenericInstanceTypeCoordinateBase) ProductPrefix() string { return "GenericInstanceTypeCoordinate" }
func (b *GenericInstanceTypeCoordinateBase) ProductElements() []any {
    b.requireOrdinaryCoordinate()
	return []any{b.gname, b.args}
}

type CollectionTypeCoordinate struct {
	GenericInstanceTypeCoordinateBase
	cc *rt.EnumValue
}

func NewCollectionTypeCoordinate(ct CollectionType, etc TypeCoordinate) *CollectionTypeCoordinate {
    sourceDomainCoordinateNativeGuard(etc)
	x := &CollectionTypeCoordinate{}
	x.initGenericInstanceTypeCoordinate(CollectionClassObj.CcName(CollectionClassObj.GetCC(ct)), []TypeCoordinate{etc}, ct)
	x.cc = CollectionClassObj.GetCC(ct)
	return x
}

func (x *CollectionTypeCoordinate) Cc() *rt.EnumValue { x.requireOrdinaryCoordinate();return x.cc }
func (x *CollectionTypeCoordinate) CollectTypes(p *Program) rt.Set[Type] { x.requireOrdinaryCoordinate();return rt.EmptySet[Type]() }
func (x *CollectionTypeCoordinate) TypeSubstitution() rt.Map[*TypeVar, Type] {
    x.requireOrdinaryCoordinate()
	return rt.EmptyMap[*TypeVar, Type]()
}

type MapTypeCoordinate struct{ GenericInstanceTypeCoordinateBase }

func NewMapTypeCoordinate(mt *MapType, keyCoord TypeCoordinate, valueCoord TypeCoordinate) *MapTypeCoordinate {
    sourceDomainCoordinateNativeGuard(keyCoord);sourceDomainCoordinateNativeGuard(valueCoord)
	x := &MapTypeCoordinate{}
	x.initGenericInstanceTypeCoordinate("Map", []TypeCoordinate{keyCoord, valueCoord}, mt)
	return x
}

func (x *MapTypeCoordinate) TypeSubstitution() rt.Map[*TypeVar, Type] {
    x.requireOrdinaryCoordinate()
	return rt.EmptyMap[*TypeVar, Type]()
}
func (x *MapTypeCoordinate) CollectTypes(p *Program) rt.Set[Type] { x.requireOrdinaryCoordinate();return rt.EmptySet[Type]() }

type DomainInstanceTypeCoordinate struct {
	GenericInstanceTypeCoordinateBase
	dt *DomainType
}

func NewDomainInstanceTypeCoordinate(dt *DomainType, typeArgs []TypeCoordinate) *DomainInstanceTypeCoordinate {
    for _,arg:=range typeArgs{sourceDomainCoordinateNativeGuard(arg)}
	x := &DomainInstanceTypeCoordinate{dt: dt}
	x.initGenericInstanceTypeCoordinate(dt.DomainName(), typeArgs, dt)
	return x
}

func (x *DomainInstanceTypeCoordinate) Dt() *DomainType { x.requireSourceCoordinate();return x.dt }
func (x *DomainInstanceTypeCoordinate) CollectTypes(p *Program) rt.Set[Type] {
    x.requireOrdinaryCoordinate()
	domain := p.FindDomain(x.dt.DomainName())
	return DomainInstances.CollectDomainTypes(domain, p)
}
func (x *DomainInstanceTypeCoordinate) TypeSubstitution() rt.Map[*TypeVar, Type] {
    x.requireOrdinaryCoordinate()
	return x.dt.TypVarsMap()
}

type TarjanNode[T any] struct {
	n        T
	es       []*TarjanNode[T]
	index    int
	lowIndex int
}

func NewTarjanNode[T any](n T, es []*TarjanNode[T], index int, lowIndex int) *TarjanNode[T] {
	return &TarjanNode[T]{n, es, index, lowIndex}
}

func (x *TarjanNode[T]) N() T                       { return x.n }
func (x *TarjanNode[T]) Es() []*TarjanNode[T]       { return x.es }
func (x *TarjanNode[T]) SetEs(es []*TarjanNode[T])  { x.es = es }
func (x *TarjanNode[T]) Index() int                 { return x.index }
func (x *TarjanNode[T]) SetIndex(index int)         { x.index = index }
func (x *TarjanNode[T]) LowIndex() int              { return x.lowIndex }
func (x *TarjanNode[T]) SetLowIndex(lowIndex int)   { x.lowIndex = lowIndex }
func (*TarjanNode[T]) ProductPrefix() string        { return "TarjanNode" }
func (x *TarjanNode[T]) ProductElements() []any     { return []any{x.n, x.es, x.index, x.lowIndex} }

type TarjanAR[T any] struct {
	nodes rt.Map[T, *TarjanNode[T]]
	r     *rt.Buffer[*rt.MutSet[T]]
	index int
	stack []T
	set   *rt.MutSet[T]
}

func NewTarjanAR[T any](nodes rt.Map[T, *TarjanNode[T]]) *TarjanAR[T] {
	return &TarjanAR[T]{nodes: nodes, r: rt.NewBuffer[*rt.MutSet[T]](), set: rt.NewMutSet[T]()}
}

func (x *TarjanAR[T]) Nodes() rt.Map[T, *TarjanNode[T]] { return x.nodes }
func (x *TarjanAR[T]) R() *rt.Buffer[*rt.MutSet[T]]     { return x.r }
func (x *TarjanAR[T]) Index() int                       { return x.index }
func (x *TarjanAR[T]) SetIndex(index int)               { x.index = index }
func (x *TarjanAR[T]) Stack() []T                       { return x.stack }
func (x *TarjanAR[T]) SetStack(stack []T)               { x.stack = stack }
func (x *TarjanAR[T]) Set() *rt.MutSet[T]               { return x.set }

//  def getSCCs[N, L](g: Map[N, Map[N, L]]): List[mutable.Set[N]] = {
// val tNodes = g.map { e => e._1 -> TarjanNode(e._1, null, -1, 0) }
// tNodes.values.foreach(n=>{n.es=g(n.n).keys.map(tNodes(_)).toArray})
// val ar = new TarjanAR[N](tNodes)
// for (n <- tNodes.values) {
// if (n.index == -1) {
// sccr(ar,n)
// }
// }
// ar.r.toList
// }
// def sccr[N](ar:TarjanAR[N],n: TarjanNode[N]) :Unit =
// {
// n.index = ar.index
// n.lowIndex = ar.index
// ar.index+=1
// Set the depth index for v to the smallest unused index
// ar.stack.push(n.n)
// ar.set += n.n
//
// for (sn <- n.es)
// {
// if (sn.index== -1)
// {
// sccr(ar,sn)
// if (sn.lowIndex < n.lowIndex)
// n.lowIndex = sn.lowIndex
// }else if (ar.set contains sn.n){
// if (sn.index < n.lowIndex)
// n.lowIndex = sn.index
// }
// }
// if (n.index==n.lowIndex)
// {
// assert (ar.set.nonEmpty)
// assert (ar.set contains n.n)
// var ns = new mutable.HashSet[N]
// var u = ar.stack.top
// do{
// u = ar.stack.pop()
// ar.set.remove(u)
// ns += u
// } while ( u!=n.n)
// ar.r += ns
// }
// }
//
// case class DPEdge(s: DomainParameter,l:Type,t:DomainParameter )
//
// def getDomainDependencies(p:Program,d:Domain) : Set[DPEdge] =
// getDomainTypeInstances(d).flatMap{
// case dt2 : DomainType => dt2.typVarsMap.flatMap{
// case (tv2:TypeVar,tv:TypeVar) => Seq(DPEdge(DomainParameter(d,tv), tv, DomainParameter(p.findDomain(dt2.domainName),tv2)))
// case (tv2:TypeVar,dt3:DomainType) => getTVs(dt3).flatMap{
// tv=>Seq(DPEdge(DomainParameter(d, tv), dt3, DomainParameter(p.findDomain(dt2.domainName), tv2)))
// }
// case _ => Seq()
// }
// case _ => Seq()
// }
func (o *DomainInstancesT) GetTVs(t Type) rt.Set[*TypeVar] {
	switch x := t.(type) {
	case *TypeVar:
		return rt.SetOf(x)
	case *DomainType:
		return rt.SetOf(x.TypeParameters()...).MinusAll(x.TypVarsMap().Keys()).PlusAll(
			rt.FlatMap(x.TypVarsMap().Values(), func(t Type) []*TypeVar { return o.GetTVs(t).ToSeq() }))
	case CollectionType:
		return o.GetTVs(x.ElementType())
	case *MapType:
		return o.GetTVs(x.KeyType()).Union(o.GetTVs(x.ValueType()))
	}
	return rt.EmptySet[*TypeVar]()
}

func (*DomainInstancesT) GetDomainTypeInstances(d *Domain) rt.Set[Type] {
	return rt.SetOf(Node_DeepCollect(d, func(n Node) (Type, bool) { t, ok := n.(Type); return t, ok })...)
}
