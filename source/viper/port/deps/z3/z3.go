// Package z3 calls the stock upstream Z3 library through its public C interface, z3.h. It provides the part of the
// Java API com.microsoft.z3 4.16.0 that Silicon's Z3-API prover uses, with the behaviour of those Java classes.
// It contains no solver code. See API.md.
//
// Source: deps z3 (library binding, not a Viper source file)
package z3

/*
#cgo LDFLAGS: -lz3

#include <stdint.h>
#include <stdlib.h>
#include <z3.h>

// Z3's default error handler calls exit(1). As in the Java binding, a handler that does nothing replaces it, and the
// error code is checked after every call.
static void viper_ignore_error(Z3_context c, Z3_error_code e) { (void)c; (void)e; }
static void viper_ignore_errors(Z3_context c) { Z3_set_error_handler(c, viper_ignore_error); }

// A Z3_symbol can be a tagged integer instead of an address. The Go runtime rejects small integers in pointer
// variables, so that symbols cross the boundary as integers.
static uintptr_t viper_mk_string_symbol(Z3_context c, Z3_string s) { return (uintptr_t)Z3_mk_string_symbol(c, s); }
static uintptr_t viper_get_decl_name(Z3_context c, Z3_func_decl d) { return (uintptr_t)Z3_get_decl_name(c, d); }
static Z3_symbol_kind viper_get_symbol_kind(Z3_context c, uintptr_t s) { return Z3_get_symbol_kind(c, (Z3_symbol)s); }
static int viper_get_symbol_int(Z3_context c, uintptr_t s) { return Z3_get_symbol_int(c, (Z3_symbol)s); }
static Z3_string viper_get_symbol_string(Z3_context c, uintptr_t s) { return Z3_get_symbol_string(c, (Z3_symbol)s); }
static Z3_sort viper_mk_uninterpreted_sort(Z3_context c, uintptr_t s) { return Z3_mk_uninterpreted_sort(c, (Z3_symbol)s); }
static Z3_ast viper_mk_const(Z3_context c, uintptr_t s, Z3_sort t) { return Z3_mk_const(c, (Z3_symbol)s, t); }
static Z3_func_decl viper_mk_func_decl(Z3_context c, uintptr_t s, unsigned n, Z3_sort const *domain, Z3_sort range) {
	return Z3_mk_func_decl(c, (Z3_symbol)s, n, domain, range);
}
static Z3_constructor viper_mk_constructor(Z3_context c, uintptr_t name, uintptr_t recognizer, unsigned n,
		uintptr_t const *fields, Z3_sort const *sorts, unsigned *sort_refs) {
	return Z3_mk_constructor(c, (Z3_symbol)name, (Z3_symbol)recognizer, n, (Z3_symbol const *)fields, sorts, sort_refs);
}
static Z3_sort viper_mk_datatype(Z3_context c, uintptr_t name, unsigned n, Z3_constructor *constructors) {
	return Z3_mk_datatype(c, (Z3_symbol)name, n, constructors);
}
static Z3_ast viper_mk_quantifier_const_ex(Z3_context c, bool is_forall, unsigned weight, uintptr_t quantifier_id,
		uintptr_t skolem_id, unsigned num_bound, Z3_app const *bound, unsigned num_patterns, Z3_pattern const *patterns,
		unsigned num_no_patterns, Z3_ast const *no_patterns, Z3_ast body) {
	return Z3_mk_quantifier_const_ex(c, is_forall, weight, (Z3_symbol)quantifier_id, (Z3_symbol)skolem_id, num_bound, bound,
		num_patterns, patterns, num_no_patterns, no_patterns, body);
}
static Z3_ast_vector viper_parse_smtlib2_string(Z3_context c, Z3_string str, unsigned num_sorts, uintptr_t const *sort_names,
		Z3_sort const *sorts, unsigned num_decls, uintptr_t const *decl_names, Z3_func_decl const *decls) {
	return Z3_parse_smtlib2_string(c, str, num_sorts, (Z3_symbol const *)sort_names, sorts, num_decls,
		(Z3_symbol const *)decl_names, decls);
}
static void viper_params_set_bool(Z3_context c, Z3_params p, uintptr_t k, bool v) { Z3_params_set_bool(c, p, (Z3_symbol)k, v); }
static void viper_params_set_uint(Z3_context c, Z3_params p, uintptr_t k, unsigned v) { Z3_params_set_uint(c, p, (Z3_symbol)k, v); }
static void viper_params_set_double(Z3_context c, Z3_params p, uintptr_t k, double v) { Z3_params_set_double(c, p, (Z3_symbol)k, v); }
static void viper_params_set_symbol(Z3_context c, Z3_params p, uintptr_t k, uintptr_t v) {
	Z3_params_set_symbol(c, p, (Z3_symbol)k, (Z3_symbol)v);
}
static Z3_param_kind viper_param_descrs_get_kind(Z3_context c, Z3_param_descrs p, uintptr_t k) {
	return Z3_param_descrs_get_kind(c, p, (Z3_symbol)k);
}
*/
import "C"

import (
	"math/big"
	"runtime"
	"strconv"
	"sync"
	"unsafe"

	"gobra-direct/viper/rt"
)

// Exception is com.microsoft.z3.Z3Exception.
type Exception struct{ rt.Throwable }

func NewException(message string) *Exception {
	return &Exception{rt.NewThrowable("com.microsoft.z3.Z3Exception", message)}
}

// Message is getMessage().
func (e *Exception) Message() string { return e.Msg }

// GetFullVersion is Version.getFullVersion(), for example "Z3 4.16.0.0".
func GetFullVersion() string { return C.GoString(C.Z3_get_full_version()) }

// Status is the enumeration Status.
type Status int

const (
	StatusUnsatisfiable Status = -1
	StatusUnknown       Status = 0
	StatusSatisfiable   Status = 1
)

func (s Status) String() string {
	switch s {
	case StatusUnsatisfiable:
		return "UNSATISFIABLE"
	case StatusSatisfiable:
		return "SATISFIABLE"
	}
	return "UNKNOWN"
}

// ParamKind is the enumeration Z3_param_kind.
type ParamKind int

const (
	ParamKindUint    ParamKind = C.Z3_PK_UINT
	ParamKindBool    ParamKind = C.Z3_PK_BOOL
	ParamKindDouble  ParamKind = C.Z3_PK_DOUBLE
	ParamKindSymbol  ParamKind = C.Z3_PK_SYMBOL
	ParamKindString  ParamKind = C.Z3_PK_STRING
	ParamKindOther   ParamKind = C.Z3_PK_OTHER
	ParamKindInvalid ParamKind = C.Z3_PK_INVALID
)

// ---- Context and reference counting

// reference is the queue entry of one native object. It must not point to the Go object that owns the native one.
type reference struct {
	prev, next *reference
	release    func() // decRef
}

// Context is com.microsoft.z3.Context. As in Java, only one thread (goroutine) at a time may use a context and the
// objects that belong to it, and Close has to be called explicitly.
type Context struct {
	raw        C.Z3_context // nil once closed
	references reference    // head of the ring of live native objects
	mu         sync.Mutex
	dead       []*reference // entries whose owner was garbage collected; guarded by mu
	intSort    Sort
	realSort   Sort
}

// creationLock is Context.creation_lock: contexts are created and deleted one at a time.
var creationLock sync.Mutex

// NewContext is new Context(settings).
func NewContext(settings rt.Map[string, string]) *Context {
	creationLock.Lock()
	defer creationLock.Unlock()
	cfg := C.Z3_mk_config()
	for _, kv := range settings.Entries() {
		k, v := C.CString(kv.F1), C.CString(kv.F2)
		C.Z3_set_param_value(cfg, k, v)
		C.free(unsafe.Pointer(k))
		C.free(unsafe.Pointer(v))
	}
	raw := C.Z3_mk_context_rc(cfg)
	C.Z3_del_config(cfg)
	if raw == nil {
		panic(NewException("Object allocation failed."))
	}
	c := &Context{raw: raw}
	c.references.prev, c.references.next = &c.references, &c.references
	C.viper_ignore_errors(raw)
	C.Z3_set_ast_print_mode(raw, C.Z3_PRINT_SMTLIB2_COMPLIANT)
	return c
}

// n is nCtx().
func (c *Context) n() C.Z3_context {
	if c.raw == nil {
		panic(NewException("Context closed"))
	}
	return c.raw
}

// check throws the exception for the error of the preceding call, if there was one.
func (c *Context) check() {
	if code := C.Z3_get_error_code(c.raw); code != C.Z3_OK {
		panic(NewException(C.GoString(C.Z3_get_error_msg(c.raw, code))))
	}
}

// own ties a native object to its Go owner: release runs after the owner has been garbage collected, or on Close. As in
// Z3ReferenceQueue, objects are only released while the next one is being stored, that is by the user of the context.
func own[T any](c *Context, owner *T, release func()) {
	r := &reference{prev: &c.references, next: c.references.next, release: release}
	r.next.prev = r
	c.references.next = r
	runtime.AddCleanup(owner, c.bury, r)
	c.releaseDead()
}

// bury runs on a goroutine of the Go runtime. It must not call Z3.
func (c *Context) bury(r *reference) {
	c.mu.Lock()
	c.dead = append(c.dead, r)
	c.mu.Unlock()
}

func (c *Context) releaseDead() {
	c.mu.Lock()
	dead := c.dead
	c.dead = nil
	c.mu.Unlock()
	for _, r := range dead {
		r.release()
		r.prev.next, r.next.prev = r.next, r.prev
	}
}

// Close is close(): it releases all objects and deletes the context. Later calls do nothing.
func (c *Context) Close() {
	if c.raw == nil {
		return
	}
	for r := c.references.next; r != &c.references; r = r.next {
		r.release()
	}
	c.references.prev, c.references.next = &c.references, &c.references
	c.intSort, c.realSort = nil, nil
	creationLock.Lock()
	C.Z3_del_context(c.raw)
	creationLock.Unlock()
	c.raw = nil
}

// match is checkContextMatch.
func match[T interface{ context() *Context }](c *Context, others ...T) {
	for _, o := range others {
		if o.context() != c {
			panic(NewException("Context mismatch"))
		}
	}
}

// UpdateParamValue is updateParamValue(id, value).
func (c *Context) UpdateParamValue(id string, value string) {
	k, v := C.CString(id), C.CString(value)
	defer C.free(unsafe.Pointer(k))
	defer C.free(unsafe.Pointer(v))
	C.Z3_update_param_value(c.n(), k, v)
	c.check()
}

// ---- Symbols

// Symbol is the class Symbol. Like Java's, it defines equality but no hash code, so that sets tell apart two objects
// for the same symbol.
type Symbol interface {
	context() *Context
	native() C.uintptr_t
	Equals(other any) bool
	String() string
}

type symbol struct {
	ctx *Context
	id  C.uintptr_t
}

func (s *symbol) context() *Context   { return s.ctx }
func (s *symbol) native() C.uintptr_t { return s.id }
func (s *symbol) Equals(other any) bool {
	o, ok := other.(*symbol)
	return ok && o.id == s.id
}

func (s *symbol) String() string {
	kind := C.viper_get_symbol_kind(s.ctx.n(), s.id)
	s.ctx.check()
	if kind == C.Z3_INT_SYMBOL {
		i := C.viper_get_symbol_int(s.ctx.n(), s.id)
		s.ctx.check()
		return strconv.Itoa(int(i))
	}
	str := C.viper_get_symbol_string(s.ctx.n(), s.id)
	s.ctx.check()
	return C.GoString(str)
}

// MkSymbol is mkSymbol(name).
func (c *Context) MkSymbol(name string) Symbol {
	s := C.CString(name)
	defer C.free(unsafe.Pointer(s))
	id := C.viper_mk_string_symbol(c.n(), s)
	c.check()
	return &symbol{c, id}
}

// nativeSymbol is getNativeObject(s), which is 0 for null.
func nativeSymbol(s Symbol) C.uintptr_t {
	if s == nil {
		return 0
	}
	return s.native()
}

func nativeSymbols(ss []Symbol) *C.uintptr_t {
	return unsafe.SliceData(rt.Map1(ss, nativeSymbol))
}

// ---- Terms, sorts and function declarations

// AST is the class AST: every node of Z3's syntax trees.
type AST interface {
	context() *Context
	native() C.Z3_ast
	Equals(other any) bool
	HashCode() int32
	String() string
}

type ast struct {
	ctx *Context
	id  C.Z3_ast
}

// init takes a reference to the native object at once, because an unreferenced one only lives until the next call.
func (a *ast) init(c *Context, id C.Z3_ast) {
	a.ctx, a.id = c, id
	C.Z3_inc_ref(c.n(), id)
	c.check()
	own(c, a, func() { C.Z3_dec_ref(c.raw, id) })
}

func (a *ast) context() *Context { return a.ctx }
func (a *ast) native() C.Z3_ast  { return a.id }

func (a *ast) Equals(other any) bool {
	o, ok := other.(AST)
	if !ok || a.ctx != o.context() {
		return false
	}
	eq := C.Z3_is_eq_ast(a.ctx.n(), a.id, o.native())
	a.ctx.check()
	return bool(eq)
}

func (a *ast) HashCode() int32 {
	h := C.Z3_get_ast_hash(a.ctx.n(), a.id)
	a.ctx.check()
	return int32(h)
}

func (a *ast) String() string {
	s := C.Z3_ast_to_string(a.ctx.n(), a.id)
	a.ctx.check()
	return C.GoString(s)
}

// nativeASTs is arrayToNative. Sorts, function declarations, patterns and applications are the same kind of pointer as
// terms, so that callers convert the result to the array type that they need.
func nativeASTs[A AST](as []A) unsafe.Pointer {
	return unsafe.Pointer(unsafe.SliceData(rt.Map1(as, func(a A) C.Z3_ast {
		if any(a) == nil {
			return nil
		}
		return a.native()
	})))
}

// Sort is the class Sort.
type Sort interface {
	AST
	isSort()
}

type sort struct{ ast }

func (*sort) isSort() {}
func (s *sort) String() string {
	str := C.Z3_sort_to_string(s.ctx.n(), C.Z3_sort(unsafe.Pointer(s.id)))
	s.ctx.check()
	return C.GoString(str)
}

func nativeSort(s Sort) C.Z3_sort { return C.Z3_sort(unsafe.Pointer(s.native())) }

func (c *Context) sortOf(id C.Z3_sort) Sort {
	c.check()
	s := &sort{}
	s.init(c, C.Z3_ast(unsafe.Pointer(id)))
	return s
}

func (c *Context) MkBoolSort() Sort { return c.sortOf(C.Z3_mk_bool_sort(c.n())) }
func (c *Context) MkIntSort() Sort  { return c.sortOf(C.Z3_mk_int_sort(c.n())) }
func (c *Context) MkRealSort() Sort { return c.sortOf(C.Z3_mk_real_sort(c.n())) }

func (c *Context) getIntSort() Sort {
	if c.intSort == nil {
		c.intSort = c.MkIntSort()
	}
	return c.intSort
}

func (c *Context) getRealSort() Sort {
	if c.realSort == nil {
		c.realSort = c.MkRealSort()
	}
	return c.realSort
}

func (c *Context) MkUninterpretedSort(name string) Sort {
	return c.sortOf(C.viper_mk_uninterpreted_sort(c.n(), c.MkSymbol(name).native()))
}

// Constructor is the class Constructor of datatype sorts.
type Constructor struct {
	ctx *Context
	n   int
	id  C.Z3_constructor
}

func (k *Constructor) context() *Context { return k.ctx }

// MkConstructor is mkConstructor(name, recognizer, fieldNames, sorts, sortRefs). A nil sort stands for the sort that
// sortRefs selects among the datatypes being declared.
func (c *Context) MkConstructor(name string, recognizer string, fieldNames []string, sorts []Sort, sortRefs []int) *Constructor {
	fields := rt.Map1(fieldNames, c.MkSymbol)
	n := len(fields)
	if n != len(sorts) {
		panic(NewException("Number of field names does not match number of sorts"))
	}
	if sortRefs != nil && len(sortRefs) != n {
		panic(NewException("Number of field names does not match number of sort refs"))
	}
	refs := make([]C.uint, n)
	for i, r := range sortRefs {
		refs[i] = C.uint(r)
	}
	id := C.viper_mk_constructor(c.n(), c.MkSymbol(name).native(), c.MkSymbol(recognizer).native(), C.uint(n),
		nativeSymbols(fields), (*C.Z3_sort)(nativeASTs(sorts)), unsafe.SliceData(refs))
	c.check()
	k := &Constructor{ctx: c, n: n, id: id}
	own(c, k, func() { C.Z3_del_constructor(c.raw, id) })
	return k
}

// query is Native.queryConstructor. It is only defined after the datatype has been declared.
func (k *Constructor) query() (C.Z3_func_decl, []C.Z3_func_decl) {
	var constructor, tester C.Z3_func_decl
	accessors := make([]C.Z3_func_decl, k.n)
	C.Z3_query_constructor(k.ctx.n(), k.id, C.uint(k.n), &constructor, &tester, unsafe.SliceData(accessors))
	k.ctx.check()
	return constructor, accessors
}

func (k *Constructor) ConstructorDecl() *FuncDecl {
	constructor, _ := k.query()
	return k.ctx.funcDeclOf(constructor)
}

func (k *Constructor) GetAccessorDecls() []*FuncDecl {
	_, accessors := k.query()
	return rt.Map1(accessors, k.ctx.funcDeclOf)
}

// DatatypeSort is the class DatatypeSort.
type DatatypeSort struct{ sort }

func (c *Context) MkDatatypeSort(name string, constructors []*Constructor) *DatatypeSort {
	match(c, constructors...)
	ids := rt.Map1(constructors, func(k *Constructor) C.Z3_constructor { return k.id })
	id := C.viper_mk_datatype(c.n(), c.MkSymbol(name).native(), C.uint(len(ids)), unsafe.SliceData(ids))
	c.check()
	s := &DatatypeSort{}
	s.init(c, C.Z3_ast(unsafe.Pointer(id)))
	return s
}

// FuncDecl is the class FuncDecl.
type FuncDecl struct{ ast }

func (f *FuncDecl) decl() C.Z3_func_decl { return C.Z3_func_decl(unsafe.Pointer(f.id)) }

func (c *Context) funcDeclOf(id C.Z3_func_decl) *FuncDecl {
	c.check()
	f := &FuncDecl{}
	f.init(c, C.Z3_ast(unsafe.Pointer(id)))
	return f
}

func (c *Context) MkFuncDecl(name string, domain []Sort, range_ Sort) *FuncDecl {
	match(c, domain...)
	match(c, range_)
	return c.funcDeclOf(C.viper_mk_func_decl(c.n(), c.MkSymbol(name).native(), C.uint(len(domain)),
		(*C.Z3_sort)(nativeASTs(domain)), nativeSort(range_)))
}

func (f *FuncDecl) String() string {
	s := C.Z3_func_decl_to_string(f.ctx.n(), f.decl())
	f.ctx.check()
	return C.GoString(s)
}

func (f *FuncDecl) GetArity() int {
	n := C.Z3_get_arity(f.ctx.n(), f.decl())
	f.ctx.check()
	return int(n)
}

func (f *FuncDecl) GetName() Symbol {
	id := C.viper_get_decl_name(f.ctx.n(), f.decl())
	f.ctx.check()
	return &symbol{f.ctx, id}
}

// Expr is the class Expr.
type Expr interface {
	AST
	GetNumArgs() int
	GetArgs() []Expr
	GetFuncDecl() *FuncDecl
	GetSort() Sort
	isExpr()
}

// BoolExpr is the class BoolExpr.
type BoolExpr interface {
	Expr
	isBoolExpr()
}

type expr struct{ ast }

func (*expr) isExpr() {}

func (e *expr) app() C.Z3_app { return C.Z3_app(unsafe.Pointer(e.id)) }

func (e *expr) GetNumArgs() int {
	n := C.Z3_get_app_num_args(e.ctx.n(), e.app())
	e.ctx.check()
	return int(n)
}

func (e *expr) GetArgs() []Expr {
	defer runtime.KeepAlive(e)
	res := make([]Expr, e.GetNumArgs())
	for i := range res {
		res[i] = e.ctx.exprOf(C.Z3_get_app_arg(e.ctx.n(), e.app(), C.uint(i)))
	}
	return res
}

func (e *expr) GetFuncDecl() *FuncDecl {
	return e.ctx.funcDeclOf(C.Z3_get_app_decl(e.ctx.n(), e.app()))
}

func (e *expr) GetSort() Sort { return e.ctx.sortOf(C.Z3_get_sort(e.ctx.n(), e.id)) }

type boolExpr struct{ expr }

func (*boolExpr) isBoolExpr() {}

// Quantifier is the class Quantifier.
type Quantifier struct{ boolExpr }

// numeral covers IntNum, BitVecNum, FPNum and FiniteDomainNum, which only differ from other terms in how they print.
type numeral struct{ expr }

func (e *numeral) String() string {
	s := C.Z3_get_numeral_string(e.ctx.n(), e.id)
	e.ctx.check()
	return C.GoString(s)
}

// RatNum is the class RatNum.
type RatNum struct{ numeral }

func (e *RatNum) bigInt(part C.Z3_ast) *big.Int {
	e.ctx.check()
	n := &numeral{}
	n.init(e.ctx, part)
	i, ok := new(big.Int).SetString(n.String(), 10)
	if !ok {
		panic(rt.NewIllegalArgumentException("For input string: \"" + n.String() + "\"")) // NumberFormatException
	}
	return i
}

func (e *RatNum) GetBigIntNumerator() *big.Int { return e.bigInt(C.Z3_get_numerator(e.ctx.n(), e.id)) }
func (e *RatNum) GetBigIntDenominator() *big.Int {
	return e.bigInt(C.Z3_get_denominator(e.ctx.n(), e.id))
}

// exprOf is Expr.create(ctx, obj): the class of the result follows from the kind and the sort of the term. Classes that
// Silicon cannot tell apart are not distinguished.
func (c *Context) exprOf(id C.Z3_ast) Expr {
	c.check()
	C.Z3_inc_ref(c.n(), id) // keeps the term alive while it is inspected
	c.check()
	defer C.Z3_dec_ref(c.raw, id)
	kind := C.Z3_get_ast_kind(c.n(), id)
	c.check()
	if kind == C.Z3_QUANTIFIER_AST {
		isForall := bool(C.Z3_is_quantifier_forall(c.n(), id))
		c.check()
		isExists := bool(C.Z3_is_quantifier_exists(c.n(), id))
		c.check()
		if isForall || isExists {
			q := &Quantifier{}
			q.init(c, id)
			return q
		}
		return c.plainExpr(id) // Lambda
	}
	if kind != C.Z3_APP_AST && kind != C.Z3_NUMERAL_AST && kind != C.Z3_VAR_AST {
		panic(NewException("Underlying object is not a term"))
	}
	s := C.Z3_get_sort(c.n(), id)
	c.check()
	sortKind := C.Z3_get_sort_kind(c.n(), s)
	c.check()
	isAlgebraic := bool(C.Z3_is_algebraic_number(c.n(), id))
	c.check()
	if isAlgebraic {
		return c.plainExpr(id)
	}
	isNumeral := bool(C.Z3_is_numeral_ast(c.n(), id))
	c.check()
	if isNumeral {
		switch sortKind {
		case C.Z3_REAL_SORT:
			r := &RatNum{}
			r.init(c, id)
			return r
		case C.Z3_INT_SORT, C.Z3_BV_SORT, C.Z3_FLOATING_POINT_SORT, C.Z3_FINITE_DOMAIN_SORT:
			n := &numeral{}
			n.init(c, id)
			return n
		}
	}
	if sortKind == C.Z3_BOOL_SORT {
		return c.boolOf(id)
	}
	return c.plainExpr(id)
}

func (c *Context) plainExpr(id C.Z3_ast) Expr {
	e := &expr{}
	e.init(c, id)
	return e
}

func (c *Context) boolOf(id C.Z3_ast) BoolExpr {
	c.check()
	b := &boolExpr{}
	b.init(c, id)
	return b
}

func (c *Context) MkTrue() BoolExpr  { return c.boolOf(C.Z3_mk_true(c.n())) }
func (c *Context) MkFalse() BoolExpr { return c.boolOf(C.Z3_mk_false(c.n())) }

// MkConst is mkConst(name, range).
func (c *Context) MkConst(name string, range_ Sort) Expr {
	match(c, range_)
	return c.exprOf(C.viper_mk_const(c.n(), c.MkSymbol(name).native(), nativeSort(range_)))
}

// MkConst2 is mkConst(f).
func (c *Context) MkConst2(f *FuncDecl) Expr { return c.MkApp(f) }

func (c *Context) MkApp(f *FuncDecl, args ...Expr) Expr {
	match(c, f)
	match(c, args...)
	return c.exprOf(C.Z3_mk_app(c.n(), f.decl(), C.uint(len(args)), (*C.Z3_ast)(nativeASTs(args))))
}

func (c *Context) MkEq(x Expr, y Expr) BoolExpr {
	match(c, x, y)
	return c.boolOf(C.Z3_mk_eq(c.n(), x.native(), y.native()))
}

func (c *Context) MkDistinct(args ...Expr) BoolExpr {
	match(c, args...)
	return c.boolOf(C.Z3_mk_distinct(c.n(), C.uint(len(args)), (*C.Z3_ast)(nativeASTs(args))))
}

func (c *Context) MkNot(a Expr) BoolExpr {
	match(c, a)
	return c.boolOf(C.Z3_mk_not(c.n(), a.native()))
}

func (c *Context) MkITE(cond Expr, thn Expr, els Expr) Expr {
	match(c, cond, thn, els)
	return c.exprOf(C.Z3_mk_ite(c.n(), cond.native(), thn.native(), els.native()))
}

func (c *Context) MkImplies(t1 Expr, t2 Expr) BoolExpr {
	match(c, t1, t2)
	return c.boolOf(C.Z3_mk_implies(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkAnd(t ...Expr) BoolExpr {
	match(c, t...)
	return c.boolOf(C.Z3_mk_and(c.n(), C.uint(len(t)), (*C.Z3_ast)(nativeASTs(t))))
}

func (c *Context) MkOr(t ...Expr) BoolExpr {
	match(c, t...)
	return c.boolOf(C.Z3_mk_or(c.n(), C.uint(len(t)), (*C.Z3_ast)(nativeASTs(t))))
}

func (c *Context) MkAdd(t ...Expr) Expr {
	match(c, t...)
	return c.exprOf(C.Z3_mk_add(c.n(), C.uint(len(t)), (*C.Z3_ast)(nativeASTs(t))))
}

func (c *Context) MkMul(t ...Expr) Expr {
	match(c, t...)
	return c.exprOf(C.Z3_mk_mul(c.n(), C.uint(len(t)), (*C.Z3_ast)(nativeASTs(t))))
}

func (c *Context) MkSub(t ...Expr) Expr {
	match(c, t...)
	return c.exprOf(C.Z3_mk_sub(c.n(), C.uint(len(t)), (*C.Z3_ast)(nativeASTs(t))))
}

func (c *Context) MkUnaryMinus(t Expr) Expr {
	match(c, t)
	return c.exprOf(C.Z3_mk_unary_minus(c.n(), t.native()))
}

func (c *Context) MkDiv(t1 Expr, t2 Expr) Expr {
	match(c, t1, t2)
	return c.exprOf(C.Z3_mk_div(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkMod(t1 Expr, t2 Expr) Expr {
	match(c, t1, t2)
	return c.exprOf(C.Z3_mk_mod(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkLt(t1 Expr, t2 Expr) BoolExpr {
	match(c, t1, t2)
	return c.boolOf(C.Z3_mk_lt(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkLe(t1 Expr, t2 Expr) BoolExpr {
	match(c, t1, t2)
	return c.boolOf(C.Z3_mk_le(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkGt(t1 Expr, t2 Expr) BoolExpr {
	match(c, t1, t2)
	return c.boolOf(C.Z3_mk_gt(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkGe(t1 Expr, t2 Expr) BoolExpr {
	match(c, t1, t2)
	return c.boolOf(C.Z3_mk_ge(c.n(), t1.native(), t2.native()))
}

func (c *Context) MkInt2Real(t Expr) Expr {
	match(c, t)
	return c.exprOf(C.Z3_mk_int2real(c.n(), t.native()))
}

// MkInt is mkInt(v) for a decimal string.
func (c *Context) MkInt(v string) Expr {
	s := C.CString(v)
	defer C.free(unsafe.Pointer(s))
	return c.exprOf(C.Z3_mk_numeral(c.n(), s, nativeSort(c.getIntSort())))
}

// MkReal is mkReal(v) for an int.
func (c *Context) MkReal(v int) Expr {
	return c.exprOf(C.Z3_mk_int(c.n(), C.int(v), nativeSort(c.getRealSort())))
}

// Pattern is the class Pattern.
type Pattern struct{ ast }

func (p *Pattern) String() string {
	s := C.Z3_pattern_to_string(p.ctx.n(), C.Z3_pattern(unsafe.Pointer(p.id)))
	p.ctx.check()
	return C.GoString(s)
}

func (c *Context) MkPattern(terms ...Expr) *Pattern {
	if len(terms) == 0 {
		panic(NewException("Cannot create a pattern from zero terms"))
	}
	id := C.Z3_mk_pattern(c.n(), C.uint(len(terms)), (*C.Z3_ast)(nativeASTs(terms)))
	c.check()
	p := &Pattern{}
	p.init(c, C.Z3_ast(unsafe.Pointer(id)))
	return p
}

// quantifier is Quantifier.of(ctx, isForall, bound, ...). Without no-patterns and names, Java calls
// Z3_mk_quantifier_const, which is Z3_mk_quantifier_const_ex with the empty values passed here.
func (c *Context) quantifier(isForall bool, bound []Expr, body Expr, weight int, patterns []*Pattern, noPatterns []Expr, quantifierID Symbol, skolemID Symbol) *Quantifier {
	match(c, noPatterns...)
	match(c, patterns...)
	match(c, body)
	id := C.viper_mk_quantifier_const_ex(c.n(), C.bool(isForall), C.uint(weight), nativeSymbol(quantifierID), nativeSymbol(skolemID),
		C.uint(len(bound)), (*C.Z3_app)(nativeASTs(bound)), C.uint(len(patterns)), (*C.Z3_pattern)(nativeASTs(patterns)),
		C.uint(len(noPatterns)), (*C.Z3_ast)(nativeASTs(noPatterns)), body.native())
	c.check()
	q := &Quantifier{}
	q.init(c, id)
	return q
}

func (c *Context) MkForall(bound []Expr, body Expr, weight int, patterns []*Pattern, noPatterns []Expr, quantifierID Symbol, skolemID Symbol) *Quantifier {
	return c.quantifier(true, bound, body, weight, patterns, noPatterns, quantifierID, skolemID)
}

func (c *Context) MkExists(bound []Expr, body Expr, weight int, patterns []*Pattern, noPatterns []Expr, quantifierID Symbol, skolemID Symbol) *Quantifier {
	return c.quantifier(false, bound, body, weight, patterns, noPatterns, quantifierID, skolemID)
}

// ParseSMTLIB2String is parseSMTLIB2String(str, sortNames, sorts, declNames, decls).
func (c *Context) ParseSMTLIB2String(str string, sortNames []Symbol, sorts []Sort, declNames []Symbol, decls []*FuncDecl) []BoolExpr {
	if len(sortNames) != len(sorts) || len(declNames) != len(decls) {
		panic(NewException("Argument size mismatch"))
	}
	s := C.CString(str)
	defer C.free(unsafe.Pointer(s))
	v := C.viper_parse_smtlib2_string(c.n(), s, C.uint(len(sorts)), nativeSymbols(sortNames), (*C.Z3_sort)(nativeASTs(sorts)),
		C.uint(len(decls)), nativeSymbols(declNames), (*C.Z3_func_decl)(nativeASTs(decls)))
	c.check()
	C.Z3_ast_vector_inc_ref(c.n(), v)
	c.check()
	defer func() { C.Z3_ast_vector_dec_ref(c.raw, v) }()
	n := C.Z3_ast_vector_size(c.n(), v)
	c.check()
	res := make([]BoolExpr, int(n))
	for i := range res {
		res[i] = c.exprOf(C.Z3_ast_vector_get(c.n(), v, C.uint(i))).(BoolExpr)
	}
	return res
}

// ---- Parameters

// Params is the class Params.
type Params struct {
	ctx *Context
	id  C.Z3_params
}

func (p *Params) context() *Context { return p.ctx }

func (c *Context) MkParams() *Params {
	id := C.Z3_mk_params(c.n())
	c.check()
	C.Z3_params_inc_ref(c.n(), id)
	c.check()
	p := &Params{c, id}
	own(c, p, func() { C.Z3_params_dec_ref(c.raw, id) })
	return p
}

func (p *Params) AddBool(name string, value bool) {
	C.viper_params_set_bool(p.ctx.n(), p.id, p.ctx.MkSymbol(name).native(), C.bool(value))
	p.ctx.check()
}

func (p *Params) AddInt(name string, value int) {
	C.viper_params_set_uint(p.ctx.n(), p.id, p.ctx.MkSymbol(name).native(), C.uint(value))
	p.ctx.check()
}

func (p *Params) AddDouble(name string, value float64) {
	C.viper_params_set_double(p.ctx.n(), p.id, p.ctx.MkSymbol(name).native(), C.double(value))
	p.ctx.check()
}

// AddString is add(name, String): Z3 takes string parameters as symbols.
func (p *Params) AddString(name string, value string) {
	C.viper_params_set_symbol(p.ctx.n(), p.id, p.ctx.MkSymbol(name).native(), p.ctx.MkSymbol(value).native())
	p.ctx.check()
}

// ParamDescrs is the class ParamDescrs.
type ParamDescrs struct {
	ctx *Context
	id  C.Z3_param_descrs
}

// GetKind is getKind(name). An unknown name gives ParamKindInvalid.
func (d *ParamDescrs) GetKind(name Symbol) ParamKind {
	kind := C.viper_param_descrs_get_kind(d.ctx.n(), d.id, name.native())
	d.ctx.check()
	return ParamKind(kind)
}

// ---- Solver

// Solver is the class Solver.
type Solver struct {
	ctx *Context
	id  C.Z3_solver
}

func (c *Context) MkSolver() *Solver {
	id := C.Z3_mk_solver(c.n())
	c.check()
	C.Z3_solver_inc_ref(c.n(), id)
	c.check()
	s := &Solver{c, id}
	own(c, s, func() { C.Z3_solver_dec_ref(c.raw, id) })
	return s
}

func (s *Solver) SetParameters(value *Params) {
	match(s.ctx, value)
	C.Z3_solver_set_params(s.ctx.n(), s.id, value.id)
	s.ctx.check()
}

func (s *Solver) GetParameterDescriptions() *ParamDescrs {
	c := s.ctx
	id := C.Z3_solver_get_param_descrs(c.n(), s.id)
	c.check()
	C.Z3_param_descrs_inc_ref(c.n(), id)
	c.check()
	d := &ParamDescrs{c, id}
	own(c, d, func() { C.Z3_param_descrs_dec_ref(c.raw, id) })
	return d
}

func (s *Solver) Push() {
	C.Z3_solver_push(s.ctx.n(), s.id)
	s.ctx.check()
}

func (s *Solver) Pop(n int) {
	C.Z3_solver_pop(s.ctx.n(), s.id, C.uint(n))
	s.ctx.check()
}

func (s *Solver) Add(constraints ...Expr) {
	match(s.ctx, constraints...)
	for _, a := range constraints {
		C.Z3_solver_assert(s.ctx.n(), s.id, a.native())
		s.ctx.check()
	}
}

// Check is check(assumptions...).
func (s *Solver) Check(assumptions ...Expr) Status {
	var r C.Z3_lbool
	if len(assumptions) == 0 {
		r = C.Z3_solver_check(s.ctx.n(), s.id)
	} else {
		r = C.Z3_solver_check_assumptions(s.ctx.n(), s.id, C.uint(len(assumptions)), (*C.Z3_ast)(nativeASTs(assumptions)))
	}
	s.ctx.check()
	switch r {
	case C.Z3_L_TRUE:
		return StatusSatisfiable
	case C.Z3_L_FALSE:
		return StatusUnsatisfiable
	}
	return StatusUnknown
}

func (s *Solver) GetReasonUnknown() string {
	reason := C.Z3_solver_get_reason_unknown(s.ctx.n(), s.id)
	s.ctx.check()
	return C.GoString(reason)
}

// ---- Statistics

// Statistics is the class Statistics.
type Statistics struct {
	ctx *Context
	id  C.Z3_stats
}

// StatisticsEntry is the class Statistics.Entry.
type StatisticsEntry struct {
	key   string
	value string
}

func (e *StatisticsEntry) Key() string            { return e.key }
func (e *StatisticsEntry) GetValueString() string { return e.value }

func (s *Solver) GetStatistics() *Statistics {
	c := s.ctx
	id := C.Z3_solver_get_statistics(c.n(), s.id)
	c.check()
	C.Z3_stats_inc_ref(c.n(), id)
	c.check()
	st := &Statistics{c, id}
	own(c, st, func() { C.Z3_stats_dec_ref(c.raw, id) })
	return st
}

func (st *Statistics) GetEntries() []*StatisticsEntry {
	c := st.ctx
	n := C.Z3_stats_size(c.n(), st.id)
	c.check()
	res := make([]*StatisticsEntry, int(n))
	for i := range res {
		idx := C.uint(i)
		key := C.GoString(C.Z3_stats_get_key(c.n(), st.id, idx))
		c.check()
		isUint := bool(C.Z3_stats_is_uint(c.n(), st.id, idx))
		c.check()
		if isUint {
			v := C.Z3_stats_get_uint_value(c.n(), st.id, idx)
			c.check()
			res[i] = &StatisticsEntry{key, strconv.Itoa(int(int32(v)))} // a Java int
			continue
		}
		isDouble := bool(C.Z3_stats_is_double(c.n(), st.id, idx))
		c.check()
		if !isDouble {
			panic(NewException("Unknown data entry value"))
		}
		v := C.Z3_stats_get_double_value(c.n(), st.id, idx)
		c.check()
		res[i] = &StatisticsEntry{key, rt.DoubleToString(float64(v))}
	}
	return res
}

// ---- Models

// Model is the class Model.
type Model struct {
	ctx *Context
	id  C.Z3_model
}

// GetModel is getModel(); nil stands for null.
func (s *Solver) GetModel() *Model {
	c := s.ctx
	id := C.Z3_solver_get_model(c.n(), s.id)
	c.check()
	if id == nil {
		return nil
	}
	C.Z3_model_inc_ref(c.n(), id)
	c.check()
	m := &Model{c, id}
	own(c, m, func() { C.Z3_model_dec_ref(c.raw, id) })
	return m
}

func (m *Model) GetConstDecls() []*FuncDecl {
	defer runtime.KeepAlive(m)
	n := C.Z3_model_get_num_consts(m.ctx.n(), m.id)
	m.ctx.check()
	res := make([]*FuncDecl, int(n))
	for i := range res {
		res[i] = m.ctx.funcDeclOf(C.Z3_model_get_const_decl(m.ctx.n(), m.id, C.uint(i)))
	}
	return res
}

func (m *Model) GetFuncDecls() []*FuncDecl {
	defer runtime.KeepAlive(m)
	n := C.Z3_model_get_num_funcs(m.ctx.n(), m.id)
	m.ctx.check()
	res := make([]*FuncDecl, int(n))
	for i := range res {
		res[i] = m.ctx.funcDeclOf(C.Z3_model_get_func_decl(m.ctx.n(), m.id, C.uint(i)))
	}
	return res
}

// GetConstInterp is getConstInterp(f); nil stands for null.
func (m *Model) GetConstInterp(f *FuncDecl) Expr {
	match(m.ctx, f)
	if f.GetArity() != 0 {
		panic(NewException("Non-zero arity functions have FunctionInterpretations as a model. Use getFuncInterp."))
	}
	id := C.Z3_model_get_const_interp(m.ctx.n(), m.id, f.decl())
	m.ctx.check()
	if id == nil {
		return nil
	}
	return m.ctx.exprOf(id)
}

// GetFuncInterp is getFuncInterp(f); nil stands for null.
func (m *Model) GetFuncInterp(f *FuncDecl) *FuncInterp {
	c := m.ctx
	match(c, f)
	if f.GetArity() == 0 {
		range_ := C.Z3_get_range(c.n(), f.decl())
		c.check()
		kind := C.Z3_get_sort_kind(c.n(), range_)
		c.check()
		id := C.Z3_model_get_const_interp(c.n(), m.id, f.decl())
		c.check()
		if kind != C.Z3_ARRAY_SORT {
			panic(NewException("Constant functions do not have a function interpretation; use getConstInterp"))
		}
		if id == nil {
			return nil
		}
		isAsArray := bool(C.Z3_is_as_array(c.n(), id))
		c.check()
		if !isAsArray {
			return nil
		}
		return m.GetFuncInterp(c.funcDeclOf(C.Z3_get_as_array_func_decl(c.n(), id)))
	}
	id := C.Z3_model_get_func_interp(c.n(), m.id, f.decl())
	c.check()
	if id == nil {
		return nil
	}
	C.Z3_func_interp_inc_ref(c.n(), id)
	c.check()
	fi := &FuncInterp{c, id}
	own(c, fi, func() { C.Z3_func_interp_dec_ref(c.raw, id) })
	return fi
}

// FuncInterp is the class FuncInterp.
type FuncInterp struct {
	ctx *Context
	id  C.Z3_func_interp
}

func (f *FuncInterp) GetEntries() []*FuncInterpEntry {
	defer runtime.KeepAlive(f)
	c := f.ctx
	n := C.Z3_func_interp_get_num_entries(c.n(), f.id)
	c.check()
	res := make([]*FuncInterpEntry, int(n))
	for i := range res {
		id := C.Z3_func_interp_get_entry(c.n(), f.id, C.uint(i))
		c.check()
		C.Z3_func_entry_inc_ref(c.n(), id)
		c.check()
		res[i] = &FuncInterpEntry{c, id}
		own(c, res[i], func() { C.Z3_func_entry_dec_ref(c.raw, id) })
	}
	return res
}

func (f *FuncInterp) GetElse() Expr {
	return f.ctx.exprOf(C.Z3_func_interp_get_else(f.ctx.n(), f.id))
}

// FuncInterpEntry is the class FuncInterp.Entry.
type FuncInterpEntry struct {
	ctx *Context
	id  C.Z3_func_entry
}

func (e *FuncInterpEntry) GetValue() Expr {
	return e.ctx.exprOf(C.Z3_func_entry_get_value(e.ctx.n(), e.id))
}

func (e *FuncInterpEntry) GetArgs() []Expr {
	defer runtime.KeepAlive(e)
	n := C.Z3_func_entry_get_num_args(e.ctx.n(), e.id)
	e.ctx.check()
	res := make([]Expr, int(n))
	for i := range res {
		res[i] = e.ctx.exprOf(C.Z3_func_entry_get_arg(e.ctx.n(), e.id, C.uint(i)))
	}
	return res
}
