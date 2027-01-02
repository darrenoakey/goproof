// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/BuiltInMemberTyping.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Trait with self type TypeInfoImpl; members are methods on *TypeInfoImpl. The overload
// `typ(tag: BuiltInMemberTag)` is TypOfBuiltInMemberTag, the name info.ExternalTypeInfo gives it.
//
// Every tag is a Scala case object, so `case XTag =>` is a comparison with the singleton
// st.XTag. An AbstractType's typing is a partial function whose domain is only the case
// pattern and its guard: a violation in the case body does not shrink the domain.
//
// PROVISIONAL hub member, not present in the port when this file was written:
//   - (*TypeInfoImpl).INT_TYPE() st.Type, `val INT_TYPE: Type = IntT(config.typeBounds.Int)`
//     of ExprTyping.scala:25. It belongs to the ExprTyping translation and is only called here.
package implementation

import (
	"fmt"
	"strings"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/typing/ghost/separation"
	"gobra-direct/frontend/sourcebase"
	pf "gobra-direct/translator/util"
	"gobra-direct/util"
)

// builtInMemberMessages is `(PNode, Vector[Type]) => Messages`.
type builtInMemberMessages = func(ast.PNode, []st.Type) []sourcebase.Message

// builtInMemberPartialTyping is a partial function literal `Vector[Type] ==> FunctionT`:
// definedAt is the pattern with its guard, body the right-hand side of the case.
type builtInMemberPartialTyping struct {
	definedAt func([]st.Type) bool
	body      func([]st.Type) *st.FunctionT
}

var _ pf.PartialFunction[[]st.Type, *st.FunctionT] = builtInMemberPartialTyping{}

func (p builtInMemberPartialTyping) IsDefinedAt(ts []st.Type) bool { return p.definedAt(ts) }

// Apply is the apply of the case literal: its own pattern match fails with a MatchError.
func (p builtInMemberPartialTyping) Apply(ts []st.Type) *st.FunctionT {
	return p.ApplyOrElse(ts, func(ts []st.Type) *st.FunctionT {
		panic("scala.MatchError: " + builtInMemberVectorString(ts))
	})
}

func (p builtInMemberPartialTyping) ApplyOrElse(ts []st.Type, fallback func([]st.Type) *st.FunctionT) *st.FunctionT {
	if p.definedAt(ts) {
		return p.body(ts)
	}
	return fallback(ts)
}

func (p builtInMemberPartialTyping) Lift() func([]st.Type) (*st.FunctionT, bool) {
	return func(ts []st.Type) (*st.FunctionT, bool) {
		if !p.definedAt(ts) {
			return nil, false
		}
		return p.body(ts), true
	}
}

// builtInMemberAnyArgs is the domain of `case args =>`.
func builtInMemberAnyArgs([]st.Type) bool { return true }

// applyBuiltInMemberTyping mirrors `abstractType.typing(args)`; an undefined argument is a
// MatchError in Scala.
func applyBuiltInMemberTyping(typ *st.AbstractType, args []st.Type) *st.FunctionT {
	res, ok := typ.Typing().Lift()(args)
	if !ok {
		panic("scala.MatchError: " + builtInMemberVectorString(args))
	}
	return res
}

// builtInMemberMkString mirrors `ts.mkString(", ")`.
func builtInMemberMkString(ts []st.Type) string {
	parts := make([]string, len(ts))
	for i, typ := range ts {
		parts[i] = fmt.Sprint(typ)
	}
	return strings.Join(parts, ", ")
}

// builtInMemberVectorString mirrors the interpolation of a Vector[Type], `s"$ts"`.
func builtInMemberVectorString(ts []st.Type) string {
	return "Vector(" + builtInMemberMkString(ts) + ")"
}

// isUnboundedIntT is the pattern `IntT(UnboundedInteger)`.
func isUnboundedIntT(typ st.Type) bool {
	i, ok := typ.(*st.IntT)
	return ok && i.Kind() == util.UnboundedInteger
}

// isNullaryPredT is the pattern `PredT(Vector())`, and equality with `PredT(Vector.empty)`.
func isNullaryPredT(typ st.Type) bool {
	p, ok := typ.(*st.PredT)
	return ok && len(p.Args()) == 0
}

// TypOfBuiltInMemberTag mirrors `def typ(tag: BuiltInMemberTag): AbstractType`:
// abstract type for BuiltInMemberTag tag.
func (t *TypeInfoImpl) TypOfBuiltInMemberTag(tag st.BuiltInMemberTag) *st.AbstractType {
	switch tt := tag.(type) {
	case st.BuiltInFunctionTag:
		switch tt {
		case st.CloseFunctionTag:
			return t.closeFunctionType()
		case st.AppendFunctionTag:
			return t.appendFunctionType()
		case st.CopyFunctionTag:
			return t.copyFunctionType()
		case st.InvariantFunctionTag:
			return st.NewAbstractType(
				func(n ast.PNode, ts []st.Type) []sourcebase.Message {
					return sourcebase.ErrorMessage(
						n,
						"Function "+st.InvariantFunctionTag.Name()+" expects an argument of type pred().",
						len(ts) != 1 || !isNullaryPredT(ts[0]),
					)
				},
				builtInMemberPartialTyping{
					definedAt: builtInMemberAnyArgs,
					body:      func(args []st.Type) *st.FunctionT { return st.NewFunctionT(args, st.BooleanT) },
				})
		}

	case st.BuiltInFPredicateTag:
		switch tt {
		case st.PredTrueFPredTag:
			return st.NewAbstractType(
				func(ast.PNode, []st.Type) []sourcebase.Message {
					return sourcebase.NoMessages() // it is well-defined for arbitrary arguments
				},
				builtInMemberPartialTyping{
					definedAt: builtInMemberAnyArgs,
					body:      func(args []st.Type) *st.FunctionT { return st.NewFunctionT(args, st.AssertionT) },
				})
		}

	case st.BuiltInMethodTag:
		switch tt {
		case st.BufferSizeMethodTag:
			return channelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, t.INT_TYPE()) // PROVISIONAL: INT_TYPE of ExprTyping
			})

		case st.SendGivenPermMethodTag:
			return channelReceiverType(sendAndBiDirections, func(c *st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.NewPredT([]st.Type{c.Elem()}))
			})

		case st.SendGotPermMethodTag:
			return channelReceiverType(sendAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.NewPredT(nil)) // we restrict it to pred()
			})

		case st.RecvGivenPermMethodTag:
			return channelReceiverType(recvAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.NewPredT(nil))
			})

		case st.RecvGotPermMethodTag:
			return channelReceiverType(recvAndBiDirections, func(c *st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.NewPredT([]st.Type{c.Elem()}))
			})

		case st.InitChannelMethodTag:
			return channelReceiverType(allDirections, func(c *st.ChannelT) *st.FunctionT {
				// init's signature is adapted to the heavy simplifications that are in place for the initial support for channels.
				// in particular, the permission for SendGivenPerm and RecvGotPerm as well as SendGotPerm and RecvGivenPerm have
				// to be equal. Thus, they get merged into two parameters: The former pair is called `proPerm` as they describe
				// the invariant that is exhaled at the sender's and inhaled at the receiver's side ("pro" because it "travels" in
				// direction of the send operation). The latter pair is merged to `contraPerm` representing the invariant that
				// "travels" in the opposite direction.
				proPermArgType := st.NewPredT([]st.Type{c.Elem()})
				contraPermArgType := st.NewPredT(nil) // pred() because we enforce that sendGotPermArgType == recvGivenPermArgType
				return st.NewFunctionT([]st.Type{proPermArgType, contraPermArgType}, st.VoidType)
			})

		case st.CreateDebtChannelMethodTag:
			return channelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				dividend := st.NewIntT(util.UnboundedInteger)
				divisor := st.NewIntT(util.UnboundedInteger)
				// val amountArgType = PermissionT
				predArgType := st.NewPredT(nil)
				return st.NewFunctionT([]st.Type{dividend, divisor /* amountArgType */, predArgType}, st.VoidType)
			})

		case st.RedeemChannelMethodTag:
			return channelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				predArgType := st.NewPredT(nil)
				return st.NewFunctionT([]st.Type{predArgType}, st.VoidType)
			})
		}

	case st.BuiltInMPredicateTag:
		switch tt {
		case st.IsChannelMPredTag:
			return channelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.AssertionT)
			})

		case st.SendChannelMPredTag:
			return channelReceiverType(sendAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.AssertionT)
			})

		case st.RecvChannelMPredTag:
			return channelReceiverType(recvAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.AssertionT)
			})

		case st.ClosedMPredTag:
			return channelReceiverType(recvAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.NewFunctionT(nil, st.AssertionT)
			})

		case st.ClosureDebtMPredTag:
			return channelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				predArgType := st.NewPredT(nil)
				dividend := st.NewIntT(util.UnboundedInteger)
				divisor := st.NewIntT(util.UnboundedInteger)
				// val amountArgType = PermissionT
				return st.NewFunctionT([]st.Type{predArgType, dividend, divisor /* amountArgType */}, st.AssertionT)
			})

		case st.TokenMPredTag:
			return channelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				predArgType := st.NewPredT(nil)
				return st.NewFunctionT([]st.Type{predArgType}, st.AssertionT)
			})
		}

	case st.BuiltInTypeTag:
		util.Violation("typ not defined for " + tt.Name())
	}
	panic(fmt.Sprintf("scala.MatchError: %T", tag)) // unreachable: the tag hierarchy is sealed
}

// closeFunctionType is the `case CloseFunctionTag` arm of typ.
func (t *TypeInfoImpl) closeFunctionType() *st.AbstractType {
	// Vector(c: ChannelT, IntT(UnboundedInteger), IntT(UnboundedInteger) /* PermissionT */, PredT(Vector())) if sendAndBiDirections.contains(c.mod)
	matches := func(ts []st.Type) bool {
		if len(ts) != 4 {
			return false
		}
		c, ok := ts[0].(*st.ChannelT)
		return ok && isUnboundedIntT(ts[1]) && isUnboundedIntT(ts[2]) /* PermissionT */ && isNullaryPredT(ts[3]) &&
			sendAndBiDirections.contains(c.Mod())
	}
	return st.NewAbstractType(
		func(n ast.PNode, ts []st.Type) []sourcebase.Message {
			if matches(ts) {
				return sourcebase.NoMessages()
			}
			return sourcebase.ErrorMessage(n, "type error: close expects parameters of bidirectional or sending channel, int, int, and pred() types but got "+builtInMemberMkString(ts), true)
		},
		builtInMemberPartialTyping{
			definedAt: matches,
			body:      func(ts []st.Type) *st.FunctionT { return st.NewFunctionT(ts, st.VoidType) },
		})
}

// appendFunctionType is the `case AppendFunctionTag` arm of typ.
func (t *TypeInfoImpl) appendFunctionType() *st.AbstractType {
	appendTypeError := func(n ast.PNode, ts []st.Type) []sourcebase.Message {
		return sourcebase.ErrorMessage(n, "type error: append expects first argument of type perm followed by a slice of type []Type and a variadic type Type... but got "+builtInMemberMkString(ts), true)
	}
	assignableTo := func(right, left st.Type, mayInit bool) bool {
		return t.AssignableTo().Apply(assignTriple{Right: right, Left: left, MayInit: mayInit})
	}
	// PermissionT +: s +: v
	matches := func(ts []st.Type) bool { return len(ts) >= 2 && st.IsPermissionT(ts[0]) }
	// case Vector(v: VariadicT) if assignableTo(v.elem, elem, mayInit)
	isAssignableVariadic := func(v []st.Type, elem st.Type, mayInit bool) bool {
		if len(v) != 1 {
			return false
		}
		variadic, ok := v[0].(*st.VariadicT)
		return ok && assignableTo(variadic.Elem(), elem, mayInit)
	}
	// case tail if tail.forall(assignableTo(_, elem, mayInit))
	allAssignable := func(tail []st.Type, elem st.Type, mayInit bool) bool {
		for _, typ := range tail {
			if !assignableTo(typ, elem, mayInit) {
				return false
			}
		}
		return true
	}

	return st.NewAbstractType(
		func(n ast.PNode, ts []st.Type) []sourcebase.Message {
			if !matches(ts) {
				return appendTypeError(n, ts)
			}
			s, v := ts[1], ts[2:]
			mayInit := t.IsEnclosingMayInit(n)
			slice, ok := t.UnderlyingType().Apply(s).(*st.SliceT)
			if !ok {
				return appendTypeError(n, ts)
			}
			switch {
			case isAssignableVariadic(v, slice.Elem(), mayInit):
				return sourcebase.NoMessages()
			case allAssignable(v, slice.Elem(), mayInit):
				return sourcebase.NoMessages()
			default:
				return appendTypeError(n, ts)
			}
		},
		builtInMemberPartialTyping{
			definedAt: matches,
			body: func(ts []st.Type) *st.FunctionT {
				s, v := ts[1], ts[2:]
				underlying := t.UnderlyingType().Apply(s)
				slice, ok := underlying.(*st.SliceT)
				if !ok {
					util.Violation(fmt.Sprintf("expected %v to have a slice type as underlying type, got %v instead", s, underlying))
				}
				switch {
				// we use the most permissive `mayInit` parameter here, as we cannot recover precise information
				// about whether it is in "mayInit" regions of the code.
				case isAssignableVariadic(v, slice.Elem(), false):
					return st.NewFunctionT(ts, s)
				case allAssignable(v, slice.Elem(), false):
					return st.NewFunctionT([]st.Type{st.PermissionT, s, st.NewVariadicT(slice.Elem())}, s)
				}
				util.Violation("Unexpected pattern found for v: " + builtInMemberVectorString(v))
				return nil
			},
		})
}

// copyFunctionType is the `case CopyFunctionTag` arm of typ.
func (t *TypeInfoImpl) copyFunctionType() *st.AbstractType {
	validArgTypes := func(t1, t2 st.Type) bool {
		u1, u2 := t.UnderlyingType().Apply(t1), t.UnderlyingType().Apply(t2)
		s1, ok1 := u1.(*st.SliceT)
		s2, ok2 := u2.(*st.SliceT)
		return ok1 && ok2 && t.IdenticalTypes().Apply(typePair{L: s1.Elem(), R: s2.Elem()})
	}
	// Vector(t1, t2, PermissionT) if validArgTypes(t1, t2)
	matches := func(ts []st.Type) bool {
		return len(ts) == 3 && st.IsPermissionT(ts[2]) && validArgTypes(ts[0], ts[1])
	}

	return st.NewAbstractType(
		func(n ast.PNode, ts []st.Type) []sourcebase.Message {
			if matches(ts) {
				return sourcebase.NoMessages()
			}
			return sourcebase.ErrorMessage(n, "type error: copy expects two slices of the same type and a permission but got "+builtInMemberMkString(ts), true)
		},
		builtInMemberPartialTyping{
			definedAt: matches,
			body: func(ts []st.Type) *st.FunctionT {
				return st.NewFunctionT(ts, t.INT_TYPE()) // PROVISIONAL: INT_TYPE of ExprTyping
			},
		})
}

// ArgGhostTyping mirrors `def argGhostTyping(tag, args): GhostType`:
// ghost typing for arguments of BuiltInMemberTag tag.
func (t *TypeInfoImpl) ArgGhostTyping(tag st.BuiltInMemberTag, args []st.Type) separation.GhostType {
	switch tag {
	case st.CloseFunctionTag:
		return separation.GhostTuple([]bool{false, true, true /* true */, true})

	case st.AppendFunctionTag:
		return separation.GhostTuple([]bool{true, false, false})

	case st.CopyFunctionTag:
		return separation.GhostTuple([]bool{false, false, true})

	case st.InvariantFunctionTag:
		return separation.GhostTuple([]bool{true})
	}

	switch tt := tag.(type) {
	case st.GhostBuiltInMember:
		if t.TypOfBuiltInMemberTag(tt).Typing().IsDefinedAt(args) {
			return ghostArgs(len(applyBuiltInMemberTyping(t.TypOfBuiltInMemberTag(tt), args).Args()))
		}
		util.Violation("argGhostTyping not defined for " + tt.Name())

	case st.BuiltInTypeTag:
		util.Violation("argGhostTyping not defined for " + tt.Name())
	}
	panic(fmt.Sprintf("scala.MatchError: %T", tag)) // unreachable: the tag hierarchy is sealed
}

// ReturnGhostTyping mirrors `def returnGhostTyping(tag, args): GhostType`:
// ghost typing for return values of BuiltInMemberTag tag.
func (t *TypeInfoImpl) ReturnGhostTyping(tag st.BuiltInMemberTag, args []st.Type) separation.GhostType {
	switch tag {
	case st.CloseFunctionTag:
		return ghostArgs(0)

	case st.AppendFunctionTag:
		return ghostArgs(0)

	case st.CopyFunctionTag:
		return separation.NotGhostType()

	// `Invariant` is a ghost function returning a single (ghost) boolean
	case st.InvariantFunctionTag:
		return ghostArgs(1)
	}

	switch tt := tag.(type) {
	case st.GhostBuiltInMember:
		// Returns 0 ghost results for functions returning `void` and 1 ghost result otherwise.
		// Members having multiple ghost results have to overwrite this function.
		if t.TypOfBuiltInMemberTag(tt).Typing().IsDefinedAt(args) {
			if applyBuiltInMemberTyping(t.TypOfBuiltInMemberTag(tt), args).Result() == st.VoidType {
				return ghostArgs(0)
			}
			return ghostArgs(1) // as a default, we pick a single ghost result.
		}
		util.Violation("returnGhostTyping not defined for " + tt.Name())

	case st.BuiltInTypeTag:
		util.Violation("returnGhostTyping not defined for " + tt.Name())
	}
	panic(fmt.Sprintf("scala.MatchError: %T", tag)) // unreachable: the tag hierarchy is sealed
}

// channelModi is a Set[ChannelModus] in insertion order, the order in which Scala's small
// immutable sets iterate and print.
type channelModi []st.ChannelModus

func (m channelModi) contains(mod st.ChannelModus) bool {
	for _, permitted := range m {
		if permitted == mod {
			return true
		}
	}
	return false
}

// String mirrors Set.toString.
func (m channelModi) String() string {
	parts := make([]string, len(m))
	for i, mod := range m {
		parts[i] = mod.String()
	}
	return "Set(" + strings.Join(parts, ", ") + ")"
}

// The three `private lazy val`s are constants, so they are shared by all TypeInfoImpl values.
var (
	allDirections       = channelModi{st.Bi, st.Send, st.Recv}
	sendAndBiDirections = channelModi{st.Bi, st.Send}
	recvAndBiDirections = channelModi{st.Bi, st.Recv}
)

// channelReceiverType simplifies creation of an AbstractType specialized to a channel being
// the (method or mpredicate) receiver.
func channelReceiverType(permittedModi channelModi, typing func(*st.ChannelT) *st.FunctionT) *st.AbstractType {
	return st.NewAbstractType(
		channelReceiverMessages(permittedModi),
		channelReceiverTyping(permittedModi, typing),
	)
}

// permittedChannelReceiver is the pattern `Vector(c: ChannelT) if permittedModi.contains(c.mod)`.
func permittedChannelReceiver(permittedModi channelModi, ts []st.Type) (*st.ChannelT, bool) {
	if len(ts) != 1 {
		return nil, false
	}
	c, ok := ts[0].(*st.ChannelT)
	if !ok || !permittedModi.contains(c.Mod()) {
		return nil, false
	}
	return c, true
}

func channelReceiverMessages(permittedModi channelModi) builtInMemberMessages {
	return func(n ast.PNode, ts []st.Type) []sourcebase.Message {
		if _, ok := permittedChannelReceiver(permittedModi, ts); ok {
			return sourcebase.NoMessages()
		}
		return sourcebase.ErrorMessage(n, "type error: expected a single argument of channel type (permitted channel modi: "+permittedModi.String()+") but got "+builtInMemberVectorString(ts), true)
	}
}

func channelReceiverTyping(permittedModi channelModi, typing func(*st.ChannelT) *st.FunctionT) pf.PartialFunction[[]st.Type, *st.FunctionT] {
	return builtInMemberPartialTyping{
		definedAt: func(ts []st.Type) bool {
			_, ok := permittedChannelReceiver(permittedModi, ts)
			return ok
		},
		body: func(ts []st.Type) *st.FunctionT {
			c, _ := permittedChannelReceiver(permittedModi, ts)
			return typing(c)
		},
	}
}

// ghostArgs mirrors `GhostType.ghostTuple(Vector.fill(arity)(true))`.
func ghostArgs(arity int) separation.GhostType {
	ghostTyping := make([]bool, arity)
	for i := range ghostTyping {
		ghostTyping[i] = true
	}
	return separation.GhostTuple(ghostTyping)
}
