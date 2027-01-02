// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala165–241 actual scan/leave/prune continuation
// and immutable Queue of fresh Tuple2(Position,OutGroup).
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourcePrettyOut func(int32)sourcePrettyBounce
type sourcePrettyOutGroup func(bool)func(sourcePrettyOut)sourcePrettyBounce
type sourcePrettyQueuePair struct{position int32;group sourcePrettyOutGroup}
type sourcePrettyQueue = sourcewriterlist.Queue[*sourcePrettyQueuePair]
type sourcePrettyTree func(int32)func(sourcePrettyQueue)sourcePrettyBounce
func sourcePrettyEmptyQueue()sourcePrettyQueue{return sourcewriterlist.EmptyQueue[*sourcePrettyQueuePair]()}
func sourcePrettyYieldIdentity(b sourcePrettyBounce)sourcePrettyBounce{return sourcePrettyBounceMap(b,func(v any)any{return v})}
func sourcePrettyScan(l int32,out sourcePrettyOutGroup,c sourcePrettyTree)sourcePrettyBounce{
    return sourcePrettyStep(func()sourcePrettyTree{
        return func(p int32)func(sourcePrettyQueue)sourcePrettyBounce{
            return func(dq sourcePrettyQueue)sourcePrettyBounce{
                if dq.IsEmpty(){
                    return &sourcePrettyCall{func()sourcePrettyBounce{
                        return sourcePrettyBounceFlatMap(c(p+l)(sourcePrettyEmptyQueue()),func(t any)sourcePrettyBounce{
                            return sourcePrettyYieldIdentity(out(false)(t.(sourcePrettyOut)))
                        })
                    }}
                }
                last:=dq.Last();s,grp:=last.position,last.group
                next:=sourcePrettyPrune(c)(p+l)
                initial:=dq.Init()
                merged:=sourcePrettyOutGroup(func(h bool)func(sourcePrettyOut)sourcePrettyBounce{
                    return func(o sourcePrettyOut)sourcePrettyBounce{
                        return &sourcePrettyCall{func()sourcePrettyBounce{
                            return sourcePrettyBounceFlatMap(out(h)(o),func(t any)sourcePrettyBounce{return sourcePrettyYieldIdentity(grp(h)(t.(sourcePrettyOut)))})
                        }}
                    }
                })
                return next(initial.Append(&sourcePrettyQueuePair{s,merged}))
            }
        }
    })
}
func sourcePrettyLeave(c sourcePrettyTree)sourcePrettyTree{
    return func(p int32)func(sourcePrettyQueue)sourcePrettyBounce{
        return func(dq sourcePrettyQueue)sourcePrettyBounce{
            if dq.IsEmpty(){return c(p)(sourcePrettyEmptyQueue())}
            if dq.Len()==1{
                grp1:=dq.Last().group
                return &sourcePrettyCall{func()sourcePrettyBounce{
                    return sourcePrettyBounceFlatMap(c(p)(sourcePrettyEmptyQueue()),func(t any)sourcePrettyBounce{return sourcePrettyYieldIdentity(grp1(true)(t.(sourcePrettyOut)))})
                }}
            }
            last:=dq.Last();s1,grp1:=last.position,last.group
            second:=dq.Init().Last();s2,grp2:=second.position,second.group
            next:=c(p)
            // Original independent dq.init.init (does not reuse the
            // earlier dq.init demanded by the second-last extractor).
            initial:=dq.Init().Init()
            merged:=sourcePrettyOutGroup(func(h bool)func(sourcePrettyOut)sourcePrettyBounce{
                return func(c0 sourcePrettyOut)sourcePrettyBounce{
                    t:=sourcePrettyOut(func(r int32)sourcePrettyBounce{
                        return &sourcePrettyCall{func()sourcePrettyBounce{
                            return sourcePrettyBounceFlatMap(grp1(p<=s1+r)(c0),func(t any)sourcePrettyBounce{return sourcePrettyYieldIdentity(t.(sourcePrettyOut)(r))})
                        }}
                    })
                    return &sourcePrettyCall{func()sourcePrettyBounce{return sourcePrettyYieldIdentity(grp2(h)(t))}}
                }
            })
            return next(initial.Append(&sourcePrettyQueuePair{s2,merged}))
        }
    }
}
func sourcePrettyPrune(c sourcePrettyTree)sourcePrettyTree{
    return func(p int32)func(sourcePrettyQueue)sourcePrettyBounce{
        return func(dq sourcePrettyQueue)sourcePrettyBounce{
            return &sourcePrettyDone{sourcePrettyOut(func(r int32)sourcePrettyBounce{
                if dq.IsEmpty(){
                    return &sourcePrettyCall{func()sourcePrettyBounce{
                        return sourcePrettyBounceFlatMap(c(p)(sourcePrettyEmptyQueue()),func(t any)sourcePrettyBounce{return sourcePrettyYieldIdentity(t.(sourcePrettyOut)(r))})
                    }}
                }
                first:=dq.Head();s,grp:=first.position,first.group
                if p>s+r{
                    return &sourcePrettyCall{func()sourcePrettyBounce{
                        return sourcePrettyBounceFlatMap(sourcePrettyPrune(c)(p)(dq.Tail()),func(t any)sourcePrettyBounce{
                            return sourcePrettyBounceFlatMap(grp(false)(t.(sourcePrettyOut)),func(t2 any)sourcePrettyBounce{return sourcePrettyYieldIdentity(t2.(sourcePrettyOut)(r))})
                        })
                    }}
                }
                return &sourcePrettyCall{func()sourcePrettyBounce{
                    return sourcePrettyBounceFlatMap(c(p)(dq),func(t any)sourcePrettyBounce{return sourcePrettyYieldIdentity(t.(sourcePrettyOut)(r))})
                }}
            })}
        }
    }
}
