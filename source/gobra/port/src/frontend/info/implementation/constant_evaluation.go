// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/ConstantEvaluation.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl. Option[T] attribute values are func() (T, bool).
// Scala's BigInt ops are *big.Int; `>>>` (unsigned shift on a Long) is implemented via
// uint64 as the Scala comment prescribes.
package implementation

import (
	"math/big"

	ast "gobra-direct/ast/frontend"
	ap "gobra-direct/ast/frontend/pattern"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type constantEvalAttrs struct {
	boolConstantEval   *sourcebase.CachedAttribute[ast.PExpression, func() (bool, bool)]
	intConstantEval    *sourcebase.CachedAttribute[ast.PExpression, func() (*big.Int, bool)]
	permConstantEval   *sourcebase.CachedAttribute[ast.PExpression, func() (*big.Int, *big.Int, bool)]
	stringConstantEval *sourcebase.CachedAttribute[ast.PExpression, func() (util.GoString, bool)]
}

const intMax = int64(^uint32(0) >> 1) // Int.MaxValue

// EvalBoolOrFail mirrors `def evalBoolOrFail(exp)`.
func (t *TypeInfoImpl) EvalBoolOrFail(exp ast.PExpression) bool {
	if v, ok := t.BoolConstantEval(exp); ok {
		return v
	}
	util.Violation("expected constant bool expression, but got " + exp.String())
	return false
}

// EvalIntOrFail mirrors `def evalIntOrFail(exp)`.
func (t *TypeInfoImpl) EvalIntOrFail(exp ast.PExpression) *big.Int {
	if v, ok := t.IntConstantEval(exp); ok {
		return v
	}
	util.Violation("expected constant int expression, but got " + exp.String())
	return nil
}

// EvalStringOrFail mirrors `def evalStringOrFail(exp)`.
func (t *TypeInfoImpl) EvalStringOrFail(exp ast.PExpression) util.GoString {
	if v, ok := t.StringConstantEval(exp); ok {
		return v
	}
	util.Violation("expected constant string expression, but got " + exp.String())
	return util.GoString{}
}

// EvalPermOrFail mirrors `def evalPermOrFail(exp)`.
func (t *TypeInfoImpl) EvalPermOrFail(exp ast.PExpression) (*big.Int, *big.Int) {
	if a, b, ok := t.PermConstantEval(exp); ok {
		return a, b
	}
	util.Violation("expected constant permission expression, but got " + exp.String())
	return nil, nil
}

// BoolConstantEval mirrors `lazy val boolConstantEval: PExpression => Option[Boolean]`.
func (t *TypeInfoImpl) BoolConstantEval(exp ast.PExpression) (bool, bool) {
	t.lazyMu.Lock()
	if t.constEval.boolConstantEval == nil {
		var attr *sourcebase.CachedAttribute[ast.PExpression, func() (bool, bool)]
		attr = sourcebase.AttrWithName[ast.PExpression]("boolConstantEval", func(e ast.PExpression) func() (bool, bool) {
			some := func(v bool) func() (bool, bool) { return func() (bool, bool) { return v, true } }
			none := func() (bool, bool) { return false, false }
			switch x := e.(type) {
			case *ast.PBoolLit:
				return some(x.Lit)
			case ast.PUnaryExp:
				if _, isNeg := x.(*ast.PNegation); isNeg {
					if v, ok := t.BoolConstantEval(unaryOperand(x)); ok {
						return some(!v)
					}
				}
				return none
			case ast.PBinaryExp:
				lx, rx := binaryOperands(x)
				l, _ := t.AsExpr(lx)
				r, _ := t.AsExpr(rx)
				auxBool := func(f func(bool, bool) bool) func() (bool, bool) {
					a, aok := t.BoolConstantEval(l)
					b, bok := t.BoolConstantEval(r)
					if !(aok && bok) {
						return none
					}
					return some(f(a, b))
				}
				auxInt := func(f func(*big.Int, *big.Int) bool) func() (bool, bool) {
					a, aok := t.IntConstantEval(l)
					b, bok := t.IntConstantEval(r)
					if !(aok && bok) {
						return none
					}
					return some(f(a, b))
				}
				lt := t.TypOfExpr(l)
				switch x.(type) {
				case *ast.PEquals:
					if lt == st.BooleanT {
						return auxBool(func(a, b bool) bool { return a == b })
					}
					if isIntT(lt) {
						return auxInt(func(a, b *big.Int) bool { return a.Cmp(b) == 0 })
					}
				case *ast.PUnequals:
					if lt == st.BooleanT {
						return auxBool(func(a, b bool) bool { return a != b })
					}
					if isIntT(lt) {
						return auxInt(func(a, b *big.Int) bool { return a.Cmp(b) != 0 })
					}
				case *ast.PAnd:
					if lt == st.BooleanT {
						return auxBool(func(a, b bool) bool { return a && b })
					}
				case *ast.POr:
					if lt == st.BooleanT {
						return auxBool(func(a, b bool) bool { return a || b })
					}
				case *ast.PLess:
					if isIntT(lt) {
						return auxInt(func(a, b *big.Int) bool { return a.Cmp(b) < 0 })
					}
				case *ast.PAtMost:
					if isIntT(lt) {
						return auxInt(func(a, b *big.Int) bool { return a.Cmp(b) <= 0 })
					}
				case *ast.PGreater:
					if isIntT(lt) {
						return auxInt(func(a, b *big.Int) bool { return a.Cmp(b) > 0 })
					}
				case *ast.PAtLeast:
					if isIntT(lt) {
						return auxInt(func(a, b *big.Int) bool { return a.Cmp(b) >= 0 })
					}
				}
				return none
			case *ast.PNamedOperand:
				if c, ok := t.Entity().Apply(x.Id).(*st.SingleConstant); ok {
					return c.Context().(info.ExternalTypeInfo).BoolConstantEvaluation(c.Exp)
				}
				return none
			case *ast.PDot:
				if c, ok := t.Entity().Apply(x.Id).(*st.SingleConstant); ok {
					return func() (bool, bool) { return t.BoolConstantEval(c.Exp) }
				}
				return none
			}
			return none
		})
		t.constEval.boolConstantEval = attr
	}
	t.lazyMu.Unlock()
	return t.constEval.boolConstantEval.Apply(exp)()
}

// IntConstantEval mirrors `lazy val intConstantEval: PExpression => Option[BigInt]`.
func (t *TypeInfoImpl) IntConstantEval(exp ast.PExpression) (*big.Int, bool) {
	t.lazyMu.Lock()
	if t.constEval.intConstantEval == nil {
		var attr *sourcebase.CachedAttribute[ast.PExpression, func() (*big.Int, bool)]
		attr = sourcebase.AttrWithName[ast.PExpression]("intConstantEval", func(e ast.PExpression) func() (*big.Int, bool) {
			some := func(v *big.Int) func() (*big.Int, bool) { return func() (*big.Int, bool) { return v, true } }
			none := func() (*big.Int, bool) { return nil, false }
			switch x := e.(type) {
			case *ast.PIntLit:
				return some(x.Lit)
			case *ast.PInvoke:
				if p, ok := t.Resolve(x); ok {
					if conv, ok := p.(*ap.Conversion); ok {
						if ut, ok := t.UnderlyingTypeP(conv.Typ); ok {
							if _, isInt := ut.(*ast.PIntegerType); isInt {
								return func() (*big.Int, bool) { return t.IntConstantEval(conv.Arg) }
							}
						}
					}
				}
				return none
			case *ast.PBitNegation:
				if it, ok := t.TypOfExpr(x.Op).(type); ok && isIntT(it) {
					kind := it.(*st.IntT).Kind()
					if constValue, ok := t.IntConstantEval(x.Operand); ok {
						switch {
						case kind == util.UnboundedInteger:
							return some(new(big.Int).Not(constValue))
						case kind.(interface{ isSigned() }) != nil && func() bool { _, ok := kind.(interface{ isSigned() }); return ok }() && func() bool { _, ok := kind.(interface{ isUnsigned() }); return !ok }():
							return some(new(big.Int).Not(constValue))
						default:
							if u, ok := kind.(util.BoundedIntegerKind); ok {
								m := new(big.Int).Add(u.Upper(), big.NewInt(1))
								return some(new(big.Int).Mod(new(big.Int).Not(constValue), m))
							}
						}
					}
				}
				return none
			case ast.PBinaryExp:
				lx, rx := binaryOperands(x)
				l, _ := t.AsExpr(lx)
				r, _ := t.AsExpr(rx)
				aux := func(f func(a, b *big.Int) *big.Int) func() (*big.Int, bool) {
					a, aok := t.IntConstantEval(l)
					b, bok := t.IntConstantEval(r)
					if !(aok && bok) {
						return none
					}
					return some(f(a, b))
				}
				var res func() (*big.Int, bool)
				switch x.(type) {
				case *ast.PAdd:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Add(a, b) })
				case *ast.PSub:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Sub(a, b) })
				case *ast.PMul:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Mul(a, b) })
				case *ast.PMod:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Mod(a, b) })
				case *ast.PDiv:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Div(a, b) })
				case *ast.PShiftLeft:
					res = aux(func(a, b *big.Int) *big.Int {
						if b.Cmp(big.NewInt(intMax)) > 0 {
							util.Violation("right-hand operand bigger than expected")
						}
						return new(big.Int).Lsh(a, uint(b.Int64()))
					})
				case *ast.PShiftRight:
					if it, ok := t.TypOfExpr(l).(*st.IntT); ok {
						_, isUnsigned := it.Kind().(interface{ isUnsigned() })
						switch {
						case it.Kind() == util.UnboundedInteger || !isUnsigned:
							res = aux(func(a, b *big.Int) *big.Int {
								if b.Cmp(big.NewInt(intMax)) > 0 {
									util.Violation("right-hand operand bigger than expected")
								}
								return new(big.Int).Rsh(a, uint(b.Int64()))
							})
						case isUnsigned:
							res = aux(func(a, b *big.Int) *big.Int {
								if a.Cmp(big.NewInt(int64(^uint64(0)>>1))) > 0 {
									util.Violation("left-hand operand bigger than expected")
								}
								if b.Cmp(big.NewInt(intMax)) > 0 {
									util.Violation("right-hand operand bigger than expected")
								}
								// >>> is not implemented for BigInt
								return new(big.Int).SetUint64(a.Uint64() >> uint(b.Int64()))
							})
						}
					}
					if res == nil {
						return none
					}
				case *ast.PBitAnd:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).And(a, b) })
				case *ast.PBitOr:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Or(a, b) })
				case *ast.PBitXor:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).Xor(a, b) })
				case *ast.PBitClear:
					res = aux(func(a, b *big.Int) *big.Int { return new(big.Int).And(a, new(big.Int).Not(b)) })
				default:
					return none
				}
				return res
			case *ast.PNamedOperand:
				if c, ok := t.Entity().Apply(x.Id).(*st.SingleConstant); ok {
					return c.Context().(info.ExternalTypeInfo).IntConstantEvaluation(c.Exp)
				}
				return none
			case *ast.PDot:
				if c, ok := t.Entity().Apply(x.Id).(*st.SingleConstant); ok {
					return c.Context().(info.ExternalTypeInfo).IntConstantEvaluation(c.Exp)
				}
				return none
			case *ast.PIota:
				constBlock, bok := t.EnclosingPConstBlock().Apply(x)()
				constClause, cok := t.EnclosingPConstDecl().Apply(x)()
				if bok && cok {
					idx := -1
					for i, spec := range constBlock.Specs.Values() {
						if spec == constClause {
							idx = i
						}
					}
					return some(big.NewInt(int64(idx)))
				}
				util.Violation("iota expression could not be found in a constant declaration")
				return none
			}
			return none
		})
		t.constEval.intConstantEval = attr
	}
	t.lazyMu.Unlock()
	return t.constEval.intConstantEval.Apply(exp)()
}

// PermConstantEval mirrors `lazy val permConstantEval: PExpression => Option[(BigInt, BigInt)]`.
func (t *TypeInfoImpl) PermConstantEval(exp ast.PExpression) (*big.Int, *big.Int, bool) {
	t.lazyMu.Lock()
	if t.constEval.permConstantEval == nil {
		t.constEval.permConstantEval = sourcebase.AttrWithName[ast.PExpression]("permConstantEval", func(e ast.PExpression) func() (*big.Int, *big.Int, bool) {
			none := func() (*big.Int, *big.Int, bool) { return nil, nil, false }
			switch x := e.(type) {
			case *ast.PDiv:
				return func() (*big.Int, *big.Int, bool) {
					dividend, dok := t.IntConstantEval(x.Left)
					divisor, sok := t.IntConstantEval(x.Right)
					if !(dok && sok) {
						return nil, nil, false
					}
					return dividend, divisor, true
				}
			case *ast.PInvoke:
				if p, ok := t.Resolve(x); ok {
					if conv, ok := p.(*ap.Conversion); ok {
						if ut, ok := t.UnderlyingTypeP(conv.Typ); ok {
							if _, isPerm := ut.(*ast.PPermissionType); isPerm {
								return func() (*big.Int, *big.Int, bool) { return t.PermConstantEval(conv.Arg) }
							}
						}
					}
				}
				return none
			default:
				util.Violation("Unexpected constant perm expression: " + e.String() + ".")
			}
			return none
		})
	}
	t.lazyMu.Unlock()
	return t.constEval.permConstantEval.Apply(exp)()
}

// StringConstantEval mirrors `lazy val stringConstantEval: PExpression => Option[GoString]`.
func (t *TypeInfoImpl) StringConstantEval(exp ast.PExpression) (util.GoString, bool) {
	t.lazyMu.Lock()
	if t.constEval.stringConstantEval == nil {
		t.constEval.stringConstantEval = sourcebase.AttrWithName[ast.PExpression]("stringConstantEval", func(e ast.PExpression) func() (util.GoString, bool) {
			some := func(v util.GoString) func() (util.GoString, bool) { return func() (util.GoString, bool) { return v, true } }
			none := func() (util.GoString, bool) { return util.GoString{}, false }
			switch x := e.(type) {
			case *ast.PStringLit:
				return some(x.Lit)
			case *ast.PAdd:
				return func() (util.GoString, bool) {
					ls, lok := t.StringConstantEval(x.Left())
					rs, rok := t.StringConstantEval(x.Right())
					if !(lok && rok) {
						return util.GoString{}, false
					}
					return ls.Concat(rs), true
				}
			}
			return none
		})
	}
	t.lazyMu.Unlock()
	return t.constEval.stringConstantEval.Apply(exp)()
}

// binaryOperands returns (left, right) of any PBinaryExp node (fields Left/Right on the concrete node).
func binaryOperands(e ast.PBinaryExp) (ast.PExpression, ast.PExpression) {
	switch x := e.(type) {
	case *ast.PAdd:
		return x.Left, x.Right
	case *ast.PAnd:
		return x.Left, x.Right
	case *ast.PAtLeast:
		return x.Left, x.Right
	case *ast.PAtMost:
		return x.Left, x.Right
	case *ast.PBitAnd:
		return x.Left, x.Right
	case *ast.PBitClear:
		return x.Left, x.Right
	case *ast.PBitOr:
		return x.Left, x.Right
	case *ast.PBitXor:
		return x.Left, x.Right
	case *ast.PDiv:
		return x.Left, x.Right
	case *ast.PEquals:
		return x.Left, x.Right
	case *ast.PGreater:
		return x.Left, x.Right
	case *ast.PLess:
		return x.Left, x.Right
	case *ast.PMod:
		return x.Left, x.Right
	case *ast.PMul:
		return x.Left, x.Right
	case *ast.POr:
		return x.Left, x.Right
	case *ast.PShiftLeft:
		return x.Left, x.Right
	case *ast.PShiftRight:
		return x.Left, x.Right
	case *ast.PSub:
		return x.Left, x.Right
	case *ast.PUnequals:
		return x.Left, x.Right
	}
	panic("binaryOperands: unmatched binary expression " + e.String())
}

// unaryOperand returns the operand of any PUnaryExp node.
func unaryOperand(e ast.PUnaryExp) ast.PExpression {
	switch x := e.(type) {
	case *ast.PBitNegation:
		return x.Operand
	case *ast.PNegation:
		return x.Operand
	case *ast.PReceive:
		return x.Operand
	case *ast.PReference:
		return x.Operand
	}
	panic("unaryOperand: unmatched unary expression " + e.String())
}
