// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/Simplifier.scala

package silver

import (
	"math/big"

	"gobra-direct/viper/rt"
)

// An implementation for simplifications on the Viper AST.
type SimplifierT struct{
    _ byte
    sourceZero,sourceOne *big.Int
}

var Simplifier = &SimplifierT{sourceZero:big.NewInt(0),sourceOne:big.NewInt(1)}

// Simplify `n`, in particular by making use of literals. For
// example, `!true` is replaced by `false`. Division and modulo with divisor
// 0 are not treated. Note that an expression with non-terminating evaluation due to endless recursion
// might be transformed to terminating expression.
func (o *SimplifierT) Simplify[T Node](n T, assumeWelldefinedness bool) T {
	isKnownWellDefined := func(e Exp) bool {
		return assumeWelldefinedness || Expressions.IsKnownWellDefined(e, rt.None[*Program]())
	}

	simplifyAndCache := func(n Node) (Node, bool) {
		rewritten, defined := o.simplifySingle(n, isKnownWellDefined)
		e, isExp := n.(Exp)
		if !defined {
			if !isExp {
				return nil, false
			}
			rewritten = n
		}
		// A rule may build new nodes around the already simplified children (e.g. `!c` for
		// `c ? false : e`), which the bottom-up traversal does not visit; simplify them too.
		// The children are cached, so this only visits the new nodes.
		simplified := rewritten
		if !rt.Same(rewritten, n) {
			simplified = o.Simplify(rewritten, assumeWelldefinedness)
		}
		if isExp {
			s := rt.As[Exp](simplified)
			e.SetSimplified(rt.Some(s))
			s.SetSimplified(rt.Some(s))
		}
		return simplified, true
	}

	// Always simplify children first, then treat parent.
	return rt.As[T](StrategyBuilder.Slim[Node](simplifyAndCache, Traverse.BottomUp()).RecurseFunc(func(n Node) ([]any, bool) {
		if e, ok := n.(Exp); ok && e.Simplified().IsDefined() {
			return nil, true
		}
		return nil, false
	}).Execute(n))
}

func simplifierIsTrue(e Exp) bool  { _, ok := e.(*TrueLit); return ok }
func simplifierIsFalse(e Exp) bool { _, ok := e.(*FalseLit); return ok }

// simplifierPerms matches two AnyPermLiterals, as the Rationals they denote.
func simplifierPerms(e1 Exp, e2 Exp) (q1 *Common_Rational, q2 *Common_Rational, ok bool) {
	p1, ok1 := AnyPermLiteral.Unapply(e1).Unpack()
	p2, ok2 := AnyPermLiteral.Unapply(e2).Unpack()
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	return Common_RationalObj.Apply(p1.F1, p1.F2), Common_RationalObj.Apply(p2.F1, p2.F2), true
}

// simplifierPermCond matches CondExp(cond, AnyPermLiteral, AnyPermLiteral).
func simplifierPermCond(e Exp) (c *CondExp, thn *Common_Rational, els *Common_Rational, ok bool) {
	c, ok = e.(*CondExp)
	if !ok {
		return nil, nil, nil, false
	}
	thn, els, ok = simplifierPerms(c.Thn(), c.Els())
	return c, thn, els, ok
}

// simplifierInts matches two IntLits.
func simplifierInts(e1 Exp, e2 Exp) (i1 *big.Int, i2 *big.Int, ok bool) {
	l1, ok1 := e1.(*IntLit)
	l2, ok2 := e2.(*IntLit)
	if !ok1 || !ok2 {
		return nil, nil, false
	}
	return l1.I(), l2.I(), true
}

// simplifySingle is the partial function simplifySingle of simplify. The upstream cases for different
// node classes are disjoint, so they are grouped by class here; within a class they keep their order.
func (o *SimplifierT) simplifySingle(n Node, isKnownWellDefined func(Exp) bool) (Node, bool) {
	// expression simplifications
	if root, ok := n.(Exp); ok && root.Simplified().IsDefined() {
		return root.Simplified().Get(), true
	}

	var pos Position
	var info Info
	if root, ok := n.(interface {
		Positioned
		Infoed
	}); ok {
		pos, info = root.Pos(), root.Info()
	}
	boolLit := func(b bool) Node { return BoolLitObj.Apply(b, pos, info, NoTrafos) }
	intLit := func(i *big.Int) Node { return NewIntLit(i, pos, info, NoTrafos) }
	not := func(e Exp) Node { return NewNot(e, pos, info, NoTrafos) }

	switch root := n.(type) {
	case *Not:
		switch e := root.Exp().(type) {
		case BoolLit:
			return boolLit(!e.Value()), true
		case *Not:
			return e.Exp(), true
		case *EqCmp:
			return NewNeCmp(e.Left(), e.Right(), pos, info, NoTrafos), true
		case *NeCmp:
			return NewEqCmp(e.Left(), e.Right(), pos, info, NoTrafos), true
		case *GtCmp:
			return NewLeCmp(e.Left(), e.Right(), pos, info, NoTrafos), true
		case *GeCmp:
			return NewLtCmp(e.Left(), e.Right(), pos, info, NoTrafos), true
		case *LtCmp:
			return NewGeCmp(e.Left(), e.Right(), pos, info, NoTrafos), true
		case *LeCmp:
			return NewGtCmp(e.Left(), e.Right(), pos, info, NoTrafos), true
		}

	case *And:
		left, right := root.Left(), root.Right()
		switch {
		case simplifierIsTrue(left):
			return right, true
		case simplifierIsTrue(right):
			return left, true
		case simplifierIsFalse(left), simplifierIsFalse(right):
			return NewFalseLit(pos, info, NoTrafos), true
		}
		p1, ok1 := left.(*FieldAccessPredicate)
		p2, ok2 := right.(*FieldAccessPredicate)
		if ok1 && ok2 && p1.PermExp().IsDefined() && p2.PermExp().IsDefined() && rt.Equal(p1.Loc(), p2.Loc()) {
			perm1, perm2 := p1.PermExp().Get(), p2.PermExp().Get()
			return NewFieldAccessPredicate(rt.As[*FieldAccess](p1.Loc()),
				rt.Some[Exp](NewPermAdd(perm1, perm2, perm1.Pos(), perm1.Info(), NoTrafos)), p1.Pos(), p1.Info(), NoTrafos), true
		}

	case *Or:
		left, right := root.Left(), root.Right()
		switch {
		case simplifierIsFalse(left):
			return right, true
		case simplifierIsFalse(right):
			return left, true
		case simplifierIsTrue(left), simplifierIsTrue(right):
			return NewTrueLit(pos, info, NoTrafos), true
		}

	case *Implies:
		l1, right := root.Left(), root.Right()
		switch {
		case simplifierIsFalse(l1):
			return NewTrueLit(pos, info, NoTrafos), true
		case simplifierIsTrue(right) && isKnownWellDefined(l1):
			return right, true
		case simplifierIsTrue(l1):
			return right, true
		}
		if i2, ok := right.(*Implies); ok {
			if rt.Equal(l1, i2.Left()) {
				return i2, true
			}
			return NewImplies(NewAnd(l1, i2.Left(), NoPosition, NoInfo, NoTrafos), i2.Right(), pos, info, NoTrafos), true
		}

	case *EqCmp:
		left, right := root.Left(), root.Right()
		// TODO (upstream): Consider checking if Expressions.proofObligations(left) is empty (requires adding the program as parameter).
		if rt.Equal(left, right) && isKnownWellDefined(left) {
			return NewTrueLit(pos, info, NoTrafos), true
		}
		lb, ok1 := left.(BoolLit)
		rb, ok2 := right.(BoolLit)
		switch {
		case ok1 && ok2:
			return boolLit(lb.Value() == rb.Value()), true
		case simplifierIsFalse(left):
			return not(right), true
		case simplifierIsFalse(right):
			return not(left), true
		case simplifierIsTrue(left):
			return right, true
		case simplifierIsTrue(right):
			return left, true
		}
		if l, r, ok := simplifierInts(left, right); ok {
			return boolLit(l.Cmp(r) == 0), true
		}
		_, null1 := left.(*NullLit)
		_, null2 := right.(*NullLit)
		if null1 && null2 {
			return NewTrueLit(pos, info, NoTrafos), true
		}
		if q1, q2, ok := simplifierPerms(left, right); ok {
			return boolLit(rt.Equal(q1, q2)), true
		}

	case *NeCmp:
		left, right := root.Left(), root.Right()
		lb, ok1 := left.(BoolLit)
		rb, ok2 := right.(BoolLit)
		switch {
		case ok1 && ok2:
			return boolLit(lb.Value() != rb.Value()), true
		case simplifierIsFalse(left):
			return right, true
		case simplifierIsFalse(right):
			return left, true
		case simplifierIsTrue(left):
			return not(right), true
		case simplifierIsTrue(right):
			return not(left), true
		}
		if l, r, ok := simplifierInts(left, right); ok {
			return boolLit(l.Cmp(r) != 0), true
		}
		_, null1 := left.(*NullLit)
		_, null2 := right.(*NullLit)
		if null1 && null2 {
			return NewFalseLit(pos, info, NoTrafos), true
		}
		if rt.Equal(left, right) && isKnownWellDefined(left) {
			return NewFalseLit(pos, info, NoTrafos), true
		}
		if q1, q2, ok := simplifierPerms(left, right); ok {
			return boolLit(!rt.Equal(q1, q2)), true
		}
		_, wildcard := left.(*WildcardPerm)
		_, none := right.(*NoPerm)
		if wildcard && none {
			return NewTrueLit(pos, info, NoTrafos), true
		}

	case *CondExp:
		return o.simplifyCondExp(root, isKnownWellDefined)

	case *Forall:
		if b, ok := root.Exp().(BoolLit); ok {
			return boolLit(b.Value()), true
		}
	case *Exists:
		if b, ok := root.Exp().(BoolLit); ok {
			return boolLit(b.Value()), true
		}

	case *Minus:
		switch e := root.Exp().(type) {
		case *IntLit:
			return intLit(new(big.Int).Neg(e.I())), true
		case *Minus:
			return e.Exp(), true
		}
	case *PermMinus:
		if e, ok := root.Exp().(*PermMinus); ok {
			return e.Exp(), true
		}

	case *PermMul:
		fst, snd := root.Left(), root.Right()
		if _, ok := snd.(*FullPerm); ok {
			return fst, true
		}
		if _, ok := fst.(*FullPerm); ok {
			return snd, true
		}
		if q1, q2, ok := simplifierPerms(fst, snd); ok {
			product := q1.Times(q2)
			return NewFractionalPerm(
				NewIntLit(product.Numerator(), pos, info, NoTrafos),
				NewIntLit(product.Denominator(), pos, info, NoTrafos), pos, info, NoTrafos), true
		}
		if _, ok := snd.(*NoPerm); ok && isKnownWellDefined(fst) {
			return snd, true
		}
		if _, ok := fst.(*NoPerm); ok && isKnownWellDefined(snd) {
			return fst, true
		}
		if _, ok := fst.(*WildcardPerm); ok && isKnownWellDefined(snd) {
			return fst, true
		}
		if _, ok := snd.(*WildcardPerm); ok && isKnownWellDefined(fst) {
			return snd, true
		}

	case *PermGeCmp:
		a, b := root.Left(), root.Right()
		if rt.Equal(a, b) && isKnownWellDefined(a) {
			return NewTrueLit(pos, info, NoTrafos), true
		}
		if q1, q2, ok := simplifierPerms(a, b); ok {
			return boolLit(q1.Ge(q2)), true
		}
	case *PermLeCmp:
		a, b := root.Left(), root.Right()
		if rt.Equal(a, b) && isKnownWellDefined(a) {
			return NewTrueLit(pos, info, NoTrafos), true
		}
		if q1, q2, ok := simplifierPerms(a, b); ok {
			return boolLit(q1.Le(q2)), true
		}
		_, none := a.(*NoPerm)
		_, wildcard := b.(*WildcardPerm)
		if none && wildcard {
			return NewTrueLit(pos, info, NoTrafos), true
		}
	case *PermGtCmp:
		a, b := root.Left(), root.Right()
		if rt.Equal(a, b) && isKnownWellDefined(a) {
			return NewFalseLit(pos, info, NoTrafos), true
		}
		if q1, q2, ok := simplifierPerms(a, b); ok {
			return boolLit(q1.Gt(q2)), true
		}
	case *PermLtCmp:
		a, b := root.Left(), root.Right()
		if rt.Equal(a, b) && isKnownWellDefined(a) {
			return NewFalseLit(pos, info, NoTrafos), true
		}
		if q1, q2, ok := simplifierPerms(a, b); ok {
			return boolLit(q1.Lt(q2)), true
		}

	case *DebugPermMin:
		left, right := root.Left(), root.Right()
		if q1, q2, ok := simplifierPerms(left, right); ok {
			if q1.Lt(q2) {
				return left, true
			}
			return right, true
		}
		if _, ok := left.(*NoPerm); ok && isKnownWellDefined(right) {
			return NewNoPerm(NoPosition, NoInfo, NoTrafos), true
		}
		if _, ok := right.(*NoPerm); ok && isKnownWellDefined(left) {
			return NewNoPerm(NoPosition, NoInfo, NoTrafos), true
		}
		// minimum of a literal and a conditional between two literals, in either order
		minWithCond := func(literal Exp, conditional Exp) (Node, bool) {
			p, ok := AnyPermLiteral.Unapply(literal).Unpack()
			if !ok {
				return nil, false
			}
			c, thn, els, ok := simplifierPermCond(conditional)
			if !ok {
				return nil, false
			}
			q := Common_RationalObj.Apply(p.F1, p.F2)
			thn2, els2 := c.Thn(), c.Els()
			if q.Lt(thn) {
				thn2 = literal
			}
			if q.Lt(els) {
				els2 = literal
			}
			return NewCondExp(c.Cond(), thn2, els2, pos, info, NoTrafos), true
		}
		if r, ok := minWithCond(left, right); ok {
			return r, true
		}
		return minWithCond(right, left)

	case *PermSub:
		left, right := root.Left(), root.Right()
		if q1, q2, ok := simplifierPerms(left, right); ok {
			diff := q1.Minus(q2)
			return o.RatToPerm(diff, pos, info, root.ErrT()), true
		}
		if _, ok := right.(*NoPerm); ok {
			return left, true
		}
		if p, ok := AnyPermLiteral.Unapply(left).Unpack(); ok {
			if c, thn, els, ok := simplifierPermCond(right); ok {
				q := Common_RationalObj.Apply(p.F1, p.F2)
				thn2 := o.RatToPerm(q.Minus(thn), pos, info, NoTrafos)
				els2 := o.RatToPerm(q.Minus(els), pos, info, NoTrafos)
				return NewCondExp(c.Cond(), thn2, els2, pos, info, NoTrafos), true
			}
		}
		if p, ok := AnyPermLiteral.Unapply(right).Unpack(); ok {
			if c, thn, els, ok := simplifierPermCond(left); ok {
				q := Common_RationalObj.Apply(p.F1, p.F2)
				thn2 := o.RatToPerm(thn.Minus(q), pos, info, NoTrafos)
				els2 := o.RatToPerm(els.Minus(q), pos, info, NoTrafos)
				return NewCondExp(c.Cond(), thn2, els2, pos, info, NoTrafos), true
			}
		}

	case *PermAdd:
		left, right := root.Left(), root.Right()
		if q1, q2, ok := simplifierPerms(left, right); ok {
			sum := q1.Plus(q2)
			return o.RatToPerm(sum, pos, info, root.ErrT()), true
		}
		if _, ok := left.(*NoPerm); ok {
			return right, true
		}
		if _, ok := right.(*NoPerm); ok {
			return left, true
		}

	case *GeCmp:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return boolLit(l.Cmp(r) >= 0), true
		}
	case *GtCmp:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return boolLit(l.Cmp(r) > 0), true
		}
	case *LeCmp:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return boolLit(l.Cmp(r) <= 0), true
		}
	case *LtCmp:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return boolLit(l.Cmp(r) < 0), true
		}
	case *Add:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return intLit(new(big.Int).Add(l, r)), true
		}
	case *Sub:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return intLit(new(big.Int).Sub(l, r)), true
		}
	case *Mul:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok {
			return intLit(new(big.Int).Mul(l, r)), true
		}
	// In the general case, Viper uses the SMT division and modulo. Scala's division is not in-sync with SMT division.
	// For nonnegative dividends and divisors, all used division and modulo definitions coincide. So, in order to not
	// not make any assumptions on the SMT division, division and modulo are simplified only if the dividend and divisor
	// are nonnegative. Also see Carbon PR #448.
	case *Div:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok && l.Cmp(o.bigIntZero()) >= 0 && r.Cmp(o.bigIntZero()) > 0 {
			return intLit(new(big.Int).Quo(l, r)), true
		}
	case *Mod:
		if l, r, ok := simplifierInts(root.Left(), root.Right()); ok && l.Cmp(o.bigIntZero()) >= 0 && r.Cmp(o.bigIntZero()) > 0 {
			return intLit(new(big.Int).Rem(l, r)), true
		}

	// statement simplifications
	case *Seqn:
		emptyStmt := Statements.EmptyStmt()
		// Remove empty Seqn (including unnecessary scopedDecls). Upstream compares the statement
		// EmptyStmt with the list ss, so this case never applies.
		if rt.Equal(emptyStmt, root.Ss()) {
			return emptyStmt, true
		}
		isEmpty := func(s Stmt) bool { return rt.Equal(s, emptyStmt) }
		if rt.Exists(root.Ss(), isEmpty) { // remove empty statements
			newSS := rt.FilterNot(root.Ss(), isEmpty)
			return NewSeqn(newSS, root.ScopedSeqnDeclarations(), root.Pos(), root.Info(), root.ErrT()), true
		}
	case *If:
		emptyStmt := Statements.EmptyStmt()
		switch {
		case rt.Equal(root.Thn(), emptyStmt) && rt.Equal(root.Els(), emptyStmt): // remove empty If clause
			return emptyStmt, true
		case simplifierIsTrue(root.Cond()): // remove trivial If conditions
			return root.Thn(), true
		case simplifierIsFalse(root.Cond()): // remove trivial If conditions
			return root.Els(), true
		}
	}
	return nil, false
}

// simplifyCondExp holds the CondExp cases of simplifySingle, in upstream order.
func (*SimplifierT) simplifyCondExp(root *CondExp, isKnownWellDefined func(Exp) bool) (Node, bool) {
	pos, info := root.Pos(), root.Info()
	c1, ifTrue, ifFalse := root.Cond(), root.Thn(), root.Els()
	cond := func(c Exp, t Exp, e Exp) Node { return NewCondExp(c, t, e, pos, info, NoTrafos) }
	// connectives and negations that inherit the metadata of the condition they replace
	notOf := func(c Exp) Exp { return NewNot(c, c.Pos(), c.Info(), NoTrafos) }
	and := func(a Exp, b Exp) Exp { return NewAnd(a, b, c1.Pos(), c1.Info(), NoTrafos) }
	or := func(a Exp, b Exp) Exp { return NewOr(a, b, c1.Pos(), c1.Info(), NoTrafos) }

	switch {
	case simplifierIsTrue(c1):
		return ifTrue, true
	case simplifierIsFalse(c1):
		return ifFalse, true
	case rt.Equal(ifTrue, ifFalse) && isKnownWellDefined(c1) && isKnownWellDefined(ifTrue):
		return ifTrue, true
	case simplifierIsFalse(ifTrue) && simplifierIsTrue(ifFalse):
		return NewNot(c1, pos, info, NoTrafos), true
	case simplifierIsTrue(ifTrue) && simplifierIsFalse(ifFalse):
		return c1, true
	case simplifierIsFalse(ifTrue):
		return NewAnd(NewNot(c1, NoPosition, NoInfo, NoTrafos), ifFalse, pos, info, NoTrafos), true
	case simplifierIsTrue(ifTrue):
		if ifFalse.IsPure() {
			return NewOr(c1, ifFalse, pos, info, NoTrafos), true
		}
		return NewImplies(NewNot(c1, NoPosition, NoInfo, NoTrafos), ifFalse, pos, info, NoTrafos), true
	case simplifierIsFalse(ifFalse):
		return NewAnd(c1, ifTrue, pos, info, NoTrafos), true
	case simplifierIsTrue(ifFalse):
		return NewImplies(c1, ifTrue, pos, info, NoTrafos), true
	}

	thn, thnIsCond := ifTrue.(*CondExp)
	els, elsIsCond := ifFalse.(*CondExp)
	if thnIsCond && rt.Equal(c1, thn.Cond()) {
		a, c := thn.Thn(), ifFalse
		if rt.Equal(a, c) && isKnownWellDefined(c1) {
			return a, true
		}
		return cond(c1, a, c), true
	}
	if elsIsCond && rt.Equal(c1, els.Cond()) {
		a, c := ifTrue, els.Els()
		if rt.Equal(a, c) && isKnownWellDefined(c1) {
			return a, true
		}
		return cond(c1, a, c), true
	}
	if thnIsCond {
		c2, a, b, c := thn.Cond(), thn.Thn(), thn.Els(), ifFalse
		if rt.Equal(a, c) {
			return cond(and(c1, notOf(c2)), b, a), true
		}
		if rt.Equal(b, c) {
			return cond(and(c1, c2), a, b), true
		}
	}
	if elsIsCond {
		a, c2, b, c := ifTrue, els.Cond(), els.Thn(), els.Els()
		if rt.Equal(a, b) {
			return cond(or(c1, c2), a, c), true
		}
		if rt.Equal(a, c) {
			return cond(or(c1, notOf(c2)), a, b), true
		}
	}
	if i, ok := ifFalse.(*Implies); ok && rt.Equal(ifTrue, i.Right()) {
		return NewImplies(or(c1, i.Left()), ifTrue, pos, info, NoTrafos), true
	}
	if i, ok := ifTrue.(*Implies); ok && rt.Equal(i.Right(), ifFalse) {
		return NewImplies(or(notOf(c1), i.Left()), i.Right(), pos, info, NoTrafos), true
	}
	return nil, false
}

func (*SimplifierT) bigIntZero() *big.Int { return big.NewInt(0) }
func (*SimplifierT) bigIntOne() *big.Int  { return big.NewInt(1) }

type AnyPermLiteralT struct{ _ byte }

var AnyPermLiteral = &AnyPermLiteralT{}

func (*AnyPermLiteralT) Unapply(p Exp) rt.Option[rt.Tuple2[*big.Int, *big.Int]] {
	switch x := p.(type) {
	case *FullPerm:
		return rt.Some(rt.T2(Simplifier.bigIntOne(), Simplifier.bigIntOne()))
	case *NoPerm:
		return rt.Some(rt.T2(Simplifier.bigIntZero(), Simplifier.bigIntOne()))
	case *FractionalPerm:
		if n, d, ok := simplifierInts(x.Left(), x.Right()); ok {
			return rt.Some(rt.T2(n, d))
		}
	}
	return rt.None[rt.Tuple2[*big.Int, *big.Int]]()
}

func (*SimplifierT) RatToPerm(q *Common_Rational, pos Position, info Info, errT ErrorTrafo) PermExp {
	if q.Equals(Common_RationalObj.Zero()) {
		return NewNoPerm(pos, info, errT)
	} else if q.Equals(Common_RationalObj.One()) {
		return NewFullPerm(pos, info, errT)
	}
	return NewFractionalPerm(NewIntLit(q.Numerator(), pos, info, errT), NewIntLit(q.Denominator(), pos, info, errT), pos, info, errT)
}
