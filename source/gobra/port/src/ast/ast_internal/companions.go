// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/internal/Program.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06,
// the companion objects (MethodBody, Assignee, Accessible, Expr, Ref, Addressable, BinaryExpr,
// Parameter, GlobalConst) and the case classes nested inside them. The nested classes follow
// program.go's conventions: markers of every extends clause, Info field, require -> panic.
package internal

import (
	"fmt"
	"math/big"
	"reflect"
	"sort"
	"unsafe"

	frontend "gobra-direct/ast/frontend"
	"gobra-direct/reporting"
	"gobra-direct/theory"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

// ---- object MethodBody ----

// MethodBodyEmpty mirrors `object MethodBody { def empty(info) = MethodBody(Vector.empty, MethodBodySeqn(Vector.empty)(info), Vector.empty)(info) }`.
func MethodBodyEmpty(info reporting.ParserInfo) *MethodBody {
	return NewMethodBody([]BlockDeclaration{}, NewMethodBodySeqn([]Stmt{}, info), []Stmt{}, info)
}

// ---- sealed trait Assignee: `def op: Expr; override def info = op.info` ----

// AssigneeOp mirrors `def op: Expr` for any Assignee.
func AssigneeOp(x Assignee) Expr {
	switch a := x.(type) {
	case *AssigneeVar:
		return a.Op
	case *AssigneePointer:
		return a.Op
	case *AssigneeField:
		return a.Op
	case *AssigneeIndex:
		return a.Op
	}
	panic("AssigneeOp: unmatched assignee")
}

// AssigneeInfo mirrors `override def info = op.info`.
func AssigneeInfo(x Assignee) reporting.ParserInfo { return AssigneeOp(x).GetInfo() }

// AssigneeUnapply mirrors `def unapply(x: Assignee): Some[Expr] = Some(x.op)`.
func AssigneeUnapply(x Assignee) (Expr, bool) { return AssigneeOp(x), true }

// AssigneeOf mirrors `def apply(op: Expr): Assignee = op match { case op: AssignableVar => Var(op); case op: Deref => Pointer(op); case op: FieldRef => Field(op); case op: IndexedExp => Index(op); case _ => violation }`.
func AssigneeOf(op Expr) Assignee {
	switch x := op.(type) {
	case AssignableVar:
		return NewAssigneeVar(x)
	case *Deref:
		return NewAssigneePointer(x)
	case *FieldRef:
		return NewAssigneeField(x)
	case *IndexedExp:
		return NewAssigneeIndex(x)
	}
	util.Violation("expected variables, dereference, field access, or index expression, but got " + op.String())
	return nil
}

// AssigneeVar mirrors `case class Var(op: AssignableVar) extends Assignee`.
type AssigneeVar struct {
	assigneeMarker
	Op AssignableVar
    sourceLazy *sourceSelectedNodeLazy
}

func NewAssigneeVar(op AssignableVar) *AssigneeVar { return &AssigneeVar{assigneeMarker{}, op,new(sourceSelectedNodeLazy)} }

// AssigneePointer mirrors `case class Pointer(op: Deref) extends Assignee`.
type AssigneePointer struct {
	assigneeMarker
	Op *Deref
    sourceLazy *sourceSelectedNodeLazy
}

func NewAssigneePointer(op *Deref) *AssigneePointer { return &AssigneePointer{assigneeMarker{}, op,new(sourceSelectedNodeLazy)} }

// AssigneeField mirrors `case class Field(op: FieldRef) extends Assignee`.
type AssigneeField struct {
	assigneeMarker
	Op *FieldRef
    sourceLazy *sourceSelectedNodeLazy
}

func NewAssigneeField(op *FieldRef) *AssigneeField { return &AssigneeField{assigneeMarker{}, op,new(sourceSelectedNodeLazy)} }

// AssigneeIndex mirrors `case class Index(op: IndexedExp) extends Assignee`.
type AssigneeIndex struct {
	assigneeMarker
	Op *IndexedExp
    sourceLazy *sourceSelectedNodeLazy
}

func NewAssigneeIndex(op *IndexedExp) *AssigneeIndex { return &AssigneeIndex{assigneeMarker{}, op,new(sourceSelectedNodeLazy)} }

// ---- sealed trait Accessible: `def op: Node; override def info = op.info` ----

// AccessibleOp mirrors `def op: Node`.
func AccessibleOp(x Accessible) Node {
	switch a := x.(type) {
	case *AccessiblePredicate:
		return a.Op
	case *AccessibleExprAccess:
		return a.Op
	case *AccessibleAddress:
		return a.Op
	case *AccessiblePredExpr:
		return a.Op
	}
	panic("AccessibleOp: unmatched accessible")
}

// AccessibleInfo mirrors `override def info = op.info`.
func AccessibleInfo(x Accessible) reporting.ParserInfo { return AccessibleOp(x).GetInfo() }

// AccessiblePredicate mirrors `case class Predicate(op: PredicateAccess) extends Accessible with TriggerExpr`.
type AccessiblePredicate struct {
	accessibleMarker
	triggerExprMarker
	Op PredicateAccess
    sourceLazy *sourceSelectedNodeLazy
}

func NewAccessiblePredicate(op PredicateAccess) *AccessiblePredicate {
	return &AccessiblePredicate{accessibleMarker{}, triggerExprMarker{}, op,new(sourceSelectedNodeLazy)}
}

// AccessibleExprAccess mirrors `case class ExprAccess(op: Expr) extends Accessible`.
type AccessibleExprAccess struct {
	accessibleMarker
	Op Expr
    sourceLazy *sourceSelectedNodeLazy
}

func NewAccessibleExprAccess(op Expr) *AccessibleExprAccess {
	return &AccessibleExprAccess{accessibleMarker{}, op,new(sourceSelectedNodeLazy)}
}

// AccessibleAddress mirrors `case class Address(op: Location) extends Accessible { require(op.typ.addressability == Shared, ...) }`.
type AccessibleAddress struct {
	accessibleMarker
	Op Location
    sourceLazy *sourceSelectedNodeLazy
}

func NewAccessibleAddress(op Location) *AccessibleAddress {
	if op.GetTyp().GetAddressability() != theory.Shared {
		panic(fmt.Sprintf("require failed: expected shared location, but got %s :: %s", op.String(), op.GetTyp().String()))
	}
	return &AccessibleAddress{accessibleMarker{}, op,new(sourceSelectedNodeLazy)}
}

// AccessiblePredExpr mirrors `case class PredExpr(op: PredExprInstance) extends Accessible`.
type AccessiblePredExpr struct {
	accessibleMarker
	Op *PredExprInstance
    sourceLazy *sourceSelectedNodeLazy
}

func NewAccessiblePredExpr(op *PredExprInstance) *AccessiblePredExpr {
	return &AccessiblePredExpr{accessibleMarker{}, op,new(sourceSelectedNodeLazy)}
}

// ---- object Expr ----

// GetSubExpressions is the ordered native projection of the actual
// source Expr.getSubExpressions Set. The original overflow consumer's
// remaining Set.filter/map/foldRight phases must retain the source
// Set carrier rather than infer its factory from this slice.
func GetSubExpressions(x Expr)[]Expr{
    set,known:=ScopedSourceSubExpressions(x)
    if !known{panic("source Expr.getSubExpressions unavailable")}
    values,known:=set.Elements()
    if !known{panic("source Expr.getSubExpressions iterator unavailable")}
    return values
}

// constructorArguments mirrors productIterator: the first parameter list of the case class
// that the struct v stands for.
func constructorArgumentField(t reflect.Type,f reflect.StructField)bool{
    if f.Anonymous||!f.IsExported(){return false}
    if t.PkgPath()==internalPkgPath{
        switch f.Name{
        case "Info":return infoIsConstructorArgument[t]
        case "KeyOrder","Operator","Pretty":return false
        }
    }
    return true
}
func constructorArguments(v reflect.Value) []reflect.Value {
    t:=v.Type()
    var out []reflect.Value
    for i:=0;i<t.NumField();i++{
        if constructorArgumentField(t,t.Field(i)){out=append(out,v.Field(i))}
    }
    return out
}

// infoIsConstructorArgument lists the case classes that declare info in their first parameter
// list, e.g. `case class FullPerm(info: Source.Parser.Info)`. Only these compare it.
var infoIsConstructorArgument = map[reflect.Type]bool{
	reflect.TypeOf(FullPerm{}):     true,
	reflect.TypeOf(NoPerm{}):       true,
	reflect.TypeOf(WildcardPerm{}): true,
}

// StructuralEqual mirrors Scala's `a == b` on nodes, i.e. case-class equality.
func StructuralEqual(a, b Node) bool {
	keys := newStructuralKeys()
	return keys.of(reflect.ValueOf(a)) == keys.of(reflect.ValueOf(b))
}

// structuralKeys numbers values such that two values get the same number iff they are equal in
// Scala. A number stands for the dynamic type and the numbers of the constructor arguments, so
// comparing two numbers compares the whole trees, without hash collisions.
//
// Scala case-class trees are acyclic. In a cyclic Go graph, a reference back to an enclosing
// struct counts as the identity of that struct, so numbering terminates and two separate cycles
// are different.
type structuralKeys struct {
	numbers  map[string]int
	types    map[reflect.Type]int
	pointers map[structPointer]int
	active   map[structPointer]bool
	foreign  map[reflect.Type][]foreignValue
}

// structPointer includes the type because a struct and its first field share an address.
type structPointer struct {
	address uintptr
	typ     reflect.Type
}

type foreignValue struct {
	value any
	key   int
}

func newStructuralKeys() *structuralKeys {
	return &structuralKeys{
		numbers:  map[string]int{},
		types:    map[reflect.Type]int{},
		pointers: map[structPointer]int{},
		active:   map[structPointer]bool{},
		foreign:  map[reflect.Type][]foreignValue{},
	}
}

func (k *structuralKeys) number(description string) int {
	n, ok := k.numbers[description]
	if !ok {
		n = len(k.numbers)
		k.numbers[description] = n
	}
	return n
}

func (k *structuralKeys) typeNumber(t reflect.Type) int {
	n, ok := k.types[t]
	if !ok {
		n = len(k.types)
		k.types[t] = n
	}
	return n
}

// of returns the number of v. Pointers and interfaces are transparent: what counts is the
// dynamic type of the value they lead to.
func (k *structuralKeys) of(v reflect.Value) int {
	if !v.IsValid() {
		return k.number("nil")
	}
	if (v.Kind() == reflect.Pointer || v.Kind() == reflect.Interface) && v.IsNil() {
		return k.number("nil")
	}
	if m,ok:=v.Interface().(SourceIndexedExprMap);ok{
        // Order-independent structural-key encoding, not traversal order.
        entries:=make([]string,0,m.Len())
        for _,p:=range m.SourceEntries(){entries=append(entries,fmt.Sprintf("%d:%d",k.of(reflect.ValueOf(p.Index)),k.of(reflect.ValueOf(p.Value))))}
        sort.Strings(entries)
        return k.number("map"+fmt.Sprint(entries))
    }
    if m,ok:=v.Interface().(SourceClosureParamMap);ok{
        // Order-independent structural-key encoding, not traversal order.
        entries:=make([]string,0,m.Len())
        for _,p:=range m.SourceEntries(){
            entries=append(entries,fmt.Sprintf("%d:%d",k.of(reflect.ValueOf(int(p.Index))),k.of(reflect.ValueOf(p.Value))))
        }
        sort.Strings(entries)
        return k.number("map"+fmt.Sprint(entries))
    }
	if description, ok := describeLibraryValue(v.Interface()); ok {
		return k.number(description)
	}
	switch v.Kind() {
	case reflect.Interface:
		return k.of(v.Elem())
	case reflect.Pointer:
		if v.Elem().Kind() != reflect.Struct {
			return k.of(v.Elem())
		}
		return k.ofStructPointer(v)
	case reflect.Struct:
		return k.ofStruct(v)
	case reflect.Slice, reflect.Array:
		elems := make([]int, v.Len())
		for i := range elems {
			elems[i] = k.of(v.Index(i))
		}
		return k.number("seq" + fmt.Sprint(elems))
	case reflect.Map:
		entries := make([]string, 0, v.Len())
		iter := v.MapRange()
		for iter.Next() {
			entries = append(entries, fmt.Sprintf("%d:%d", k.of(iter.Key()), k.of(iter.Value())))
		}
		sort.Strings(entries)
		return k.number("map" + fmt.Sprint(entries))
	case reflect.String:
		return k.number("string " + v.String())
	case reflect.Bool:
		return k.number(fmt.Sprintf("bool %t", v.Bool()))
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return k.number(fmt.Sprintf("int %d", v.Int()))
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		return k.number(fmt.Sprintf("uint %d", v.Uint()))
	}
	panic("structuralKeys: no Scala equality is known for " + v.Type().String())
}

func (k *structuralKeys) ofStructPointer(v reflect.Value) int {
	p := structPointer{v.Pointer(), v.Type()}
	if n, ok := k.pointers[p]; ok {
		return n
	}
	if k.active[p] {
		return k.number(fmt.Sprintf("cycle %d %x", k.typeNumber(p.typ), p.address))
	}
	k.active[p] = true
	n := k.ofStruct(v.Elem())
	delete(k.active, p)
	k.pointers[p] = n
	return n
}

func (k *structuralKeys) ofStruct(v reflect.Value) int {
	t := v.Type()
	switch t.PkgPath() {
	case "", internalPkgPath, frontendPkgPath, reportingPkgPath:
	default:
		return k.ofForeign(v)
	}
	// The option structs (ExprOpt, AstOption, ...): the value of None is irrelevant.
	if defined := v.FieldByName("Defined"); defined.IsValid() && defined.Kind() == reflect.Bool && !defined.Bool() {
		return k.number("none")
	}
	args := constructorArguments(v)
	numbers := make([]int, len(args))
	for i, arg := range args {
		numbers[i] = k.of(arg)
	}
	return k.number(fmt.Sprintf("struct %d%v", k.typeNumber(t), numbers))
}

// ofForeign numbers a struct of the Viper port (e.g. a SourcePosition), which defines Scala's
// == as rt.Equal.
func (k *structuralKeys) ofForeign(v reflect.Value) int {
	value := v.Interface()
	if v.CanAddr() {
		value = v.Addr().Interface()
	}
	t := reflect.TypeOf(value)
	for _, known := range k.foreign[t] {
		if rt.Equal(known.value, value) {
			return known.key
		}
	}
	key := k.number(fmt.Sprintf("foreign %d %d", k.typeNumber(t), len(k.foreign[t])))
	k.foreign[t] = append(k.foreign[t], foreignValue{value, key})
	return key
}

var (
	frontendPkgPath  = reflect.TypeOf((*frontend.PIntLit)(nil)).Elem().PkgPath()
	reportingPkgPath = reflect.TypeOf((*reporting.ParserSingle)(nil)).Elem().PkgPath()
)

// describeLibraryValue describes the values whose equality is not that of their Go fields.
func describeLibraryValue(x any) (string, bool) {
	switch x := x.(type) {
	case *big.Int:
		return "BigInt " + x.String(), true
	case *big.Float:
		return "BigDecimal " + x.Text('p', 0), true
	case util.IntegerKind:
		// `sealed abstract case class IntegerKind(name: String)`: DefaultInt == IntWith64Bit.
		return "IntegerKind " + x.Name(), true
	case util.GoString:
		return "GoString " + string(x.Bytes()), true
	case util.BackendAnnotation:
		return fmt.Sprintf("BackendAnnotation %q %q", x.Key(), x.Values()), true
	case *util.BackendAnnotation:
		return describeLibraryValue(*x)
	case *frontend.PackageInfo:
		// PackageInfo.equals compares the id only.
		return "PackageInfo " + x.ID(), true
	case *LookupTable, *frontend.PositionManager, *reporting.OverwriteErrorAnnotation:
		// Plain Scala classes are compared by reference.
		return fmt.Sprintf("reference %p", x), true
	case reporting.OverwriteErrorAnnotation:
		// This class is compared by reference too, but a value has no reference. The identity of
		// its function object is the closest approximation.
		newError := x.NewError
		return fmt.Sprintf("function %x %t", *(*uintptr)(unsafe.Pointer(&newError)), x.AttachReasons), true
	}
	return "", false
}

// ---- object Ref ----

// RefOf mirrors `object Ref { def apply(ref: Expr)(info): Ref = { require(ref.typ.addressability == Shared); val pointerT = PointerT(ref.typ, reference); ref match {...} } }`.
func RefOf(ref Expr, info reporting.ParserInfo) *Ref {
	if ref.GetTyp().GetAddressability() != theory.Shared {
		panic("require failed: ref.typ.addressability == Addressability.Shared")
	}
	pointerT := NewPointerT(ref.GetTyp(), theory.Reference)
	switch x := ref.(type) {
	case *LocalVar:
		return NewRef(NewAddressableVar(x), pointerT, info)
	case *GlobalVar:
		return NewRef(NewAddressableGlobalVar(x), pointerT, info)
	case *Deref:
		return NewRef(NewAddressablePointer(x), pointerT, info)
	case *FieldRef:
		return NewRef(NewAddressableField(x), pointerT, info)
	case *IndexedExp:
		return NewRef(NewAddressableIndex(x), pointerT, info)
	}
	util.Violation("encountered unexpected addressable expression " + ref.String())
	return nil
}

// ---- sealed trait Addressable: `def op: Location; override def info = op.info` ----

// AddressableOp mirrors `def op: Location`.
func AddressableOp(x Addressable) Location {
	switch a := x.(type) {
	case *AddressableVar:
		return a.Op
	case *AddressableGlobalVar:
		return a.Op
	case *AddressablePointer:
		return a.Op
	case *AddressableField:
		return a.Op
	case *AddressableIndex:
		return a.Op
	}
	panic("AddressableOp: unmatched addressable")
}

// AddressableInfo mirrors `override def info = op.info`.
func AddressableInfo(x Addressable) reporting.ParserInfo { return AddressableOp(x).GetInfo() }

// AddressableVar mirrors `case class Var(op: LocalVar) extends Addressable`.
type AddressableVar struct {
	addressableMarker
	Op *LocalVar
    sourceLazy *sourceSelectedNodeLazy
}

func NewAddressableVar(op *LocalVar) *AddressableVar { return &AddressableVar{addressableMarker{}, op,new(sourceSelectedNodeLazy)} }

// AddressableGlobalVar mirrors `case class GlobalVar(op: in.GlobalVar) extends Addressable`.
type AddressableGlobalVar struct {
	addressableMarker
	Op *GlobalVar
    sourceLazy *sourceSelectedNodeLazy
}

func NewAddressableGlobalVar(op *GlobalVar) *AddressableGlobalVar {
	return &AddressableGlobalVar{addressableMarker{}, op,new(sourceSelectedNodeLazy)}
}

// AddressablePointer mirrors `case class Pointer(op: Deref) extends Addressable`.
type AddressablePointer struct {
	addressableMarker
	Op *Deref
    sourceLazy *sourceSelectedNodeLazy
}

func NewAddressablePointer(op *Deref) *AddressablePointer {
	return &AddressablePointer{addressableMarker{}, op,new(sourceSelectedNodeLazy)}
}

// AddressableField mirrors `case class Field(op: FieldRef) extends Addressable`.
type AddressableField struct {
	addressableMarker
	Op *FieldRef
    sourceLazy *sourceSelectedNodeLazy
}

func NewAddressableField(op *FieldRef) *AddressableField {
	return &AddressableField{addressableMarker{}, op,new(sourceSelectedNodeLazy)}
}

// AddressableIndex mirrors `case class Index(op: IndexedExp) extends Addressable`.
type AddressableIndex struct {
	addressableMarker
	Op *IndexedExp
    sourceLazy *sourceSelectedNodeLazy
}

func NewAddressableIndex(op *IndexedExp) *AddressableIndex {
	return &AddressableIndex{addressableMarker{}, op,new(sourceSelectedNodeLazy)}
}

// ---- object BinaryExpr ----

// BinaryExprUnapply mirrors `def unapply(arg: BinaryExpr): Some[(Expr, String, Expr, Type)] = Some((arg.left, arg.operator, arg.right, arg.typ))`.
func BinaryExprUnapply(arg BinaryExpr) (Expr, string, Expr, Type, bool) {
	return arg.GetLeft(), arg.GetOperator(), arg.GetRight(), arg.GetTyp(), true
}

// ---- trait Parameter / Var unapplys ----

// ParameterUnapply mirrors `sealed trait Parameter { def unapply(arg: Parameter): Some[(String, Type)] = Some((arg.id, arg.typ)) }`.
func ParameterUnapply(arg Parameter) (string, Type, bool) { return arg.Id_(), arg.GetTyp(), true }

// VarUnapply mirrors `def unapply(arg: Var): Some[(String, Type)] = Some((arg.id, arg.typ))`.
func VarUnapply(arg Var) (string, Type, bool) { return arg.Id_(), arg.GetTyp(), true }

// GlobalConstUnapply mirrors `sealed trait GlobalConst { def unapply(arg) = Some((arg.id, arg.typ)) }`.
func GlobalConstUnapply(arg GlobalConst) (string, Type, bool) { return arg.Id_(), arg.GetTyp(), true }

// ---- object Parameter ----

// ParameterIn mirrors `case class In(id: String, typ: Type)(val info) extends Parameter { require(typ.addressability == inParameter) }`.
type ParameterIn struct {
	parameterMarker
	bodyVarMarker
	varMarker
	exprMarker
	locationMarker
	Id   string
	Typ_ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func NewParameterIn(id string, typ Type, info reporting.ParserInfo) *ParameterIn {
	if typ.GetAddressability() != theory.InParameter {
		panic("require failed: typ.addressability == Addressability.inParameter")
	}
	node := &ParameterIn{parameterMarker{}, bodyVarMarker{}, varMarker{}, exprMarker{}, locationMarker{}, id, typ, info,new(sourceSelectedNodeLazy)}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

func (p *ParameterIn) GetTyp() Type                  { return p.Typ_ }
func (p *ParameterIn) Id_() string                   { return p.Id }
func (p *ParameterIn) GetInfo() reporting.ParserInfo { return p.Info }

// ParameterOut mirrors `case class Out(id: String, typ: Type)(val info) extends Parameter with AssignableVar { require(typ.addressability == outParameter) }`.
type ParameterOut struct {
	parameterMarker
	assignableVarMarker
	bodyVarMarker
	varMarker
	exprMarker
	locationMarker
	Id   string
	Typ_ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func NewParameterOut(id string, typ Type, info reporting.ParserInfo) *ParameterOut {
	if typ.GetAddressability() != theory.OutParameter {
		panic("require failed: typ.addressability == Addressability.outParameter")
	}
	node := &ParameterOut{parameterMarker{}, assignableVarMarker{}, bodyVarMarker{}, varMarker{}, exprMarker{}, locationMarker{}, id, typ, info,new(sourceSelectedNodeLazy)}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

func (p *ParameterOut) GetTyp() Type                  { return p.Typ_ }
func (p *ParameterOut) Id_() string                   { return p.Id }
func (p *ParameterOut) GetInfo() reporting.ParserInfo { return p.Info }

// ---- object GlobalConst ----

// GlobalConstVal mirrors `case class Val(id: String, typ: Type)(val info) extends GlobalConst { require(typ.addressability == constant) }`.
type GlobalConstVal struct {
	globalConstMarker
	globalMarker
	varMarker
	exprMarker
	locationMarker
	Id   string
	Typ_ Type
	Info reporting.ParserInfo
    sourceLazy *sourceSelectedNodeLazy
}

func NewGlobalConstVal(id string, typ Type, info reporting.ParserInfo) *GlobalConstVal {
	if typ.GetAddressability() != theory.Constant {
		panic("require failed: typ.addressability == Addressability.constant")
	}
	node := &GlobalConstVal{globalConstMarker{}, globalMarker{}, varMarker{}, exprMarker{}, locationMarker{}, id, typ, info,new(sourceSelectedNodeLazy)}
    node.sourceLazy.assignSuchThatOwner=node
	return node
}

func (g *GlobalConstVal) GetTyp() Type                  { return g.Typ_ }
func (g *GlobalConstVal) Id_() string                   { return g.Id }
func (g *GlobalConstVal) GetInfo() reporting.ParserInfo { return g.Info }
