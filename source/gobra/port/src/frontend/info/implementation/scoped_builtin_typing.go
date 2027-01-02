// Source: typing/BuiltInMemberTyping.scala:21-174,234-254 at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

func (t *scopedBuiltInTyping) abstractIn(_ *sourcebase.AttributeScope,tag st.BuiltInMemberTag) *st.AbstractType {
	switch tt:=tag.(type) {
	case st.BuiltInFunctionTag:
		switch tt {
		case st.CloseFunctionTag: return t.closeType()
		case st.AppendFunctionTag: return t.appendType()
		case st.CopyFunctionTag: return t.copyType()
		case st.InvariantFunctionTag:
			return newScopedAbstract(&scopedAbstractRules{
				check:scopedAnyArgs,
				messages:func(_ *sourcebase.AttributeScope,n ast.PNode,ts []st.Type) []sourcebase.Message {
					return sourcebase.ErrorMessage(n,"Function "+tt.Name()+" expects an argument of type pred().",len(ts)!=1 || !scopedSourceNullaryPredT(ts[0]))
				},
                sourceMessages:func(_ *sourcebase.AttributeScope,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
                    label:="Function "+tt.Name()+" expects an argument of type pred()."
                    size,known:=args.ScopedSourceSize();if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual invariant argument Vector"})}
                    invalid:=size!=1
                    if !invalid{
                        actual:=args.ScopedSourceAt(0)
                        // Original t(0) != PredT(Vector.empty): a fresh
                        // expected PredT is created only after length guard.
                        expected:=st.ScopedSourceEmptyPredT()
                        if pred,ok:=actual.(*st.PredT);ok{
                            av,ak:=pred.ScopedSourcePredVector();ev,ek:=expected.ScopedSourcePredVector()
                            if !ak||!ek{panic(scopedReceiverCollectionUnavailable{stage:"actual invariant PredT source equality"})}
                            as,ak:=av.ScopedSourceSize();es,ek:=ev.ScopedSourceSize()
                            if !ak||!ek{panic(scopedReceiverCollectionUnavailable{stage:"actual invariant PredT source size"})}
                            invalid=as!=es
                        }else{invalid=true}
                    }
                    return sourceGhostError(n,label,invalid).values()
                },
				body:func(_ *sourcebase.AttributeScope,ts []st.Type) *st.FunctionT { return st.NewFunctionT(ts,st.BooleanT) },
                sourceBody:func(_ *sourcebase.AttributeScope,args st.ScopedSourceFrontendTypeVector)*st.FunctionT{return st.ScopedSourceNewFunctionT(args,st.BooleanT)},
			})
		}
	case st.BuiltInFPredicateTag:
		if tt==st.PredTrueFPredTag {
			return newScopedAbstract(&scopedAbstractRules{
				check:scopedAnyArgs,
				messages:func(*sourcebase.AttributeScope,ast.PNode,[]st.Type) []sourcebase.Message { return sourcebase.NoMessages() },
                sourceMessages:func(_ *sourcebase.AttributeScope,_ ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
                    if _,known:=args.ScopedSourceSize();!known{panic(scopedReceiverCollectionUnavailable{stage:"actual predTrue argument Vector"})}
                    return sourceGhostEmptyMessages().values()
                },
				body:func(_ *sourcebase.AttributeScope,ts []st.Type) *st.FunctionT { return st.NewFunctionT(ts,st.AssertionT) },
                sourceBody:func(_ *sourcebase.AttributeScope,args st.ScopedSourceFrontendTypeVector)*st.FunctionT{return st.ScopedSourceNewFunctionT(args,st.AssertionT)},
			})
		}
	case st.BuiltInMethodTag:
		switch tt {
		case st.BufferSizeMethodTag:
			return scopedChannelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),t.IntType()) // original stable ExprTyping.INT_TYPE owner
			})

		case st.SendGivenPermMethodTag:
			return scopedChannelReceiverType(sendAndBiDirections, func(c *st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.ScopedSourceNewPredT(st.ScopedSourceTypeVector1(c.Elem())))
			})

		case st.SendGotPermMethodTag:
			return scopedChannelReceiverType(sendAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.ScopedSourceEmptyPredT()) // we restrict it to pred()
			})

		case st.RecvGivenPermMethodTag:
			return scopedChannelReceiverType(recvAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.ScopedSourceEmptyPredT())
			})

		case st.RecvGotPermMethodTag:
			return scopedChannelReceiverType(recvAndBiDirections, func(c *st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.ScopedSourceNewPredT(st.ScopedSourceTypeVector1(c.Elem())))
			})

		case st.InitChannelMethodTag:
			return scopedChannelReceiverType(allDirections, func(c *st.ChannelT) *st.FunctionT {
				// init's signature is adapted to the heavy simplifications that are in place for the initial support for channels.
				// in particular, the permission for SendGivenPerm and RecvGotPerm as well as SendGotPerm and RecvGivenPerm have
				// to be equal. Thus, they get merged into two parameters: The former pair is called `proPerm` as they describe
				// the invariant that is exhaled at the sender's and inhaled at the receiver's side ("pro" because it "travels" in
				// direction of the send operation). The latter pair is merged to `contraPerm` representing the invariant that
				// "travels" in the opposite direction.
				proPermArgType := st.ScopedSourceNewPredT(st.ScopedSourceTypeVector1(c.Elem()))
				contraPermArgType := st.ScopedSourceEmptyPredT() // pred() because we enforce that sendGotPermArgType == recvGivenPermArgType
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector2(proPermArgType,contraPermArgType),st.VoidType)
			})

		case st.CreateDebtChannelMethodTag:
			return scopedChannelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				dividend := st.NewIntT(util.UnboundedInteger)
				divisor := st.NewIntT(util.UnboundedInteger)
				// val amountArgType = PermissionT
				predArgType := st.ScopedSourceEmptyPredT()
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector3(dividend,divisor,predArgType),st.VoidType)
			})

		case st.RedeemChannelMethodTag:
			return scopedChannelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				predArgType := st.ScopedSourceEmptyPredT()
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector1(predArgType),st.VoidType)
			})
		}

	case st.BuiltInMPredicateTag:
		switch tt {
		case st.IsChannelMPredTag:
			return scopedChannelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.AssertionT)
			})

		case st.SendChannelMPredTag:
			return scopedChannelReceiverType(sendAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.AssertionT)
			})

		case st.RecvChannelMPredTag:
			return scopedChannelReceiverType(recvAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.AssertionT)
			})

		case st.ClosedMPredTag:
			return scopedChannelReceiverType(recvAndBiDirections, func(*st.ChannelT) *st.FunctionT {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector0(),st.AssertionT)
			})

		case st.ClosureDebtMPredTag:
			return scopedChannelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				predArgType := st.ScopedSourceEmptyPredT()
				dividend := st.NewIntT(util.UnboundedInteger)
				divisor := st.NewIntT(util.UnboundedInteger)
				// val amountArgType = PermissionT
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector3(predArgType,dividend,divisor),st.AssertionT)
			})

		case st.TokenMPredTag:
			return scopedChannelReceiverType(allDirections, func(*st.ChannelT) *st.FunctionT {
				predArgType := st.ScopedSourceEmptyPredT()
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector1(predArgType),st.AssertionT)
			})
		}

	case st.BuiltInTypeTag:
		util.Violation("typ not defined for " + tt.Name())
	}
	panic(fmt.Sprintf("scala.MatchError: %T", tag)) // unreachable: the tag hierarchy is sealed
}

func scopedAnyArgs(*sourcebase.AttributeScope,[]st.Type) bool { return true }

func scopedChannelReceiverType(m channelModi,apply func(*st.ChannelT) *st.FunctionT) *st.AbstractType {
	msg:=channelReceiverMessages(m) // Pure constructor-argument matcher/formatter.
	return newScopedAbstract(&scopedAbstractRules{
		check:func(_ *sourcebase.AttributeScope,ts []st.Type) bool { _,ok:=permittedChannelReceiver(m,ts); return ok },
		body:func(_ *sourcebase.AttributeScope,ts []st.Type) *st.FunctionT { c,_:=permittedChannelReceiver(m,ts); return apply(c) },
        sourceBody:func(_ *sourcebase.AttributeScope,args st.ScopedSourceFrontendTypeVector)*st.FunctionT{
            return apply(args.ScopedSourceValues()[0].(*st.ChannelT))
        },
		messages:func(_ *sourcebase.AttributeScope,n ast.PNode,ts []st.Type) []sourcebase.Message { return msg(n,ts) },
        sourceMessages:func(_ *sourcebase.AttributeScope,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
            values:=args.ScopedSourceValues()
            if _,ok:=permittedChannelReceiver(m,values);ok{return sourceGhostEmptyMessages().values()}
            return sourceGhostError(n,"type error: expected a single argument of channel type (permitted channel modi: "+m.String()+") but got "+builtInMemberVectorString(values),true).values()
        },
	})
}

func (t *scopedBuiltInTyping) closeType() *st.AbstractType {
	matches:=func(_ *sourcebase.AttributeScope,ts []st.Type) bool {
		if len(ts)!=4 { return false }
		c,ok:=ts[0].(*st.ChannelT)
		unbounded:=func(x st.Type) bool { i,ok:=x.(*st.IntT); return ok && util.EqualIntegerKinds(i.Kind(),util.UnboundedInteger) }
		return ok && unbounded(ts[1]) && unbounded(ts[2]) && scopedSourceNullaryPredT(ts[3]) && sendAndBiDirections.contains(c.Mod())
	}
	return newScopedAbstract(&scopedAbstractRules{
		check:matches,
		messages:func(s *sourcebase.AttributeScope,n ast.PNode,ts []st.Type) []sourcebase.Message {
			return sourcebase.ErrorMessage(n,"type error: close expects parameters of bidirectional or sending channel, int, int, and pred() types but got "+builtInMemberMkString(ts),!matches(s,ts))
		},
        sourceMessages:func(s *sourcebase.AttributeScope,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
            values:=args.ScopedSourceValues()
            // Original matched branch noMessages never demands rendering.
            if matches(s,values){return sourceGhostEmptyMessages().values()}
            return sourceGhostError(n,"type error: close expects parameters of bidirectional or sending channel, int, int, and pred() types but got "+builtInMemberMkString(values),true).values()
        },
		body:func(_ *sourcebase.AttributeScope,ts []st.Type) *st.FunctionT { return st.NewFunctionT(ts,st.VoidType) },
        sourceBody:func(_ *sourcebase.AttributeScope,args st.ScopedSourceFrontendTypeVector)*st.FunctionT{return st.ScopedSourceNewFunctionT(args,st.VoidType)},
	})
}

func (t *scopedBuiltInTyping) copyType() *st.AbstractType {
	matches:=func(s *sourcebase.AttributeScope,ts []st.Type) bool {
		if len(ts)!=3 || ts[2]!=st.PermissionT { return false }
		l,r:=t.underlying(s,ts[0]),t.underlying(s,ts[1])
		lt,lok:=l.(*st.SliceT)
		rt,rok:=r.(*st.SliceT)
		return lok && rok && t.identical(s,lt.Elem(),rt.Elem())
	}
	return newScopedAbstract(&scopedAbstractRules{
		check:matches,
		messages:func(s *sourcebase.AttributeScope,n ast.PNode,ts []st.Type) []sourcebase.Message {
			return sourcebase.ErrorMessage(n,"type error: copy expects two slices of the same type and a permission but got "+builtInMemberMkString(ts),!matches(s,ts))
		},
        sourceMessages:func(s *sourcebase.AttributeScope,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
            values:=args.ScopedSourceValues()
            // Original matched branch noMessages never demands rendering.
            if matches(s,values){return sourceGhostEmptyMessages().values()}
            return sourceGhostError(n,"type error: copy expects two slices of the same type and a permission but got "+builtInMemberMkString(values),true).values()
        },
		body:func(_ *sourcebase.AttributeScope,ts []st.Type) *st.FunctionT { return st.NewFunctionT(ts,t.IntType()) },
        sourceBody:func(_ *sourcebase.AttributeScope,args st.ScopedSourceFrontendTypeVector)*st.FunctionT{return st.ScopedSourceNewFunctionT(args,t.IntType())},
	})
}

func (t *scopedBuiltInTyping) appendType() *st.AbstractType {
	matches:=func(_ *sourcebase.AttributeScope,ts []st.Type) bool { return len(ts)>=2 && ts[0]==st.PermissionT }
	variadic:=func(s *sourcebase.AttributeScope,ts []st.Type,elem st.Type,mi bool) bool {
		if len(ts)!=1 { return false }
		v,ok:=ts[0].(*st.VariadicT)
		return ok && t.assignable(s,v.Elem(),elem,mi)
	}
	all:=func(s *sourcebase.AttributeScope,ts []st.Type,elem st.Type,mi bool) bool {
		for _,a:=range ts { if !t.assignable(s,a,elem,mi) { return false } }
		return true
	}
    body:=func(s *sourcebase.AttributeScope,ts []st.Type,source *st.ScopedSourceFrontendTypeVector)*st.FunctionT{
			target,args:=ts[1],ts[2:]
			u:=t.underlying(s,target)
			slice,ok:=u.(*st.SliceT)
			if !ok { util.Violation(fmt.Sprintf("expected %v to have a slice type as underlying type, got %v instead",target,u)) }
			if variadic(s,args,slice.Elem(),false) {
                if source!=nil{return st.ScopedSourceNewFunctionT(*source,target)}
                return st.NewFunctionT(ts,target)
            }
			if all(s,args,slice.Elem(),false) {
				return st.ScopedSourceNewFunctionT(st.ScopedSourceTypeVector3(st.PermissionT,target,st.NewVariadicT(slice.Elem())),target)
			}
			util.Violation("Unexpected pattern found for v: "+builtInMemberVectorString(args))
			return nil
		}
	return newScopedAbstract(&scopedAbstractRules{
		check:matches,
		messages:func(s *sourcebase.AttributeScope,n ast.PNode,ts []st.Type) []sourcebase.Message {
			if matches(s,ts) {
				mi:=t.mayInit(s,n)
				if slice,ok:=t.underlying(s,ts[1]).(*st.SliceT); ok &&
					(variadic(s,ts[2:],slice.Elem(),mi) || all(s,ts[2:],slice.Elem(),mi)) {
					return sourcebase.NoMessages()
				}
			}
			return sourcebase.ErrorMessage(n,"type error: append expects first argument of type perm followed by a slice of type []Type and a variadic type Type... but got "+builtInMemberMkString(ts),true)
		},
        sourceMessages:func(s *sourcebase.AttributeScope,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
            size,known:=args.ScopedSourceSize()
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual append argument Vector"})}
            if size!=0{
                head:=args.ScopedSourceAt(0)
                firstTail:=args.ScopedSourceDrop(1) // first actual +: extractor
                if head==st.PermissionT{
                    tailSize,known:=firstTail.ScopedSourceSize()
                    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual append first tail"})}
                    if tailSize!=0{
                        target:=firstTail.ScopedSourceAt(0)
                        tail:=firstTail.ScopedSourceDrop(1) // second +: extractor
                        mi:=t.mayInit(s,n)
                        if slice,ok:=t.underlying(s,target).(*st.SliceT);ok{
                            tailValues:=tail.ScopedSourceValues()
                            if variadic(s,tailValues,slice.Elem(),mi)||all(s,tailValues,slice.Elem(),mi){return sourceGhostEmptyMessages().values()}
                        }
                    }
                }
            }
            return sourceGhostError(n,"type error: append expects first argument of type perm followed by a slice of type []Type and a variadic type Type... but got "+builtInMemberMkString(args.ScopedSourceValues()),true).values()
        },
        body:func(s *sourcebase.AttributeScope,ts []st.Type)*st.FunctionT{return body(s,ts,nil)},
        sourceBody:func(s *sourcebase.AttributeScope,args st.ScopedSourceFrontendTypeVector)*st.FunctionT{return body(s,args.ScopedSourceValues(),&args)},
	})
}

// Source stable PredT(Vector()) pattern/equality for qualified source
// argument products; an invalid marked occurrence is technical, not a
// genuinely non-nullary predicate. Existing unmarked projection stays
// unqualified, retaining prior native behavior.
func scopedSourceNullaryPredT(value st.Type)bool{
    pred,ok:=value.(*st.PredT)
    if !ok{return false}
    if pred.ScopedSourcePredVectorMarked(){
        vector,known:=pred.ScopedSourcePredVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual nullary predicate Type Vector owner"})}
        size,known:=vector.ScopedSourceSize()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual nullary predicate Type Vector size"})}
        return size==0
    }
    return isNullaryPredT(value)
}
