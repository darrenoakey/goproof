// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala91–160 original primitive documents and final
// trampoline, actual source List layout pieces and curried IW tuple.
package silver
import(
    "strings"
    "unicode/utf8"
    "gobra-direct/viper/deps/sourcewriterlist"
)
type sourcePrettyIW struct{i,w int32}
type sourcePrettyDoc struct{apply func(*sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce}
func sourcePrettyLength(t string)int32{
    if !utf8.ValidString(t){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter String.length"})}
    var n int32
    for _,r:=range t{n++;if r>0xffff{n++}}
    return n
}
// Original nil's capture-free document lambda, reused by text("").
var sourcePrettyNilDoc=&sourcePrettyDoc{apply:func(_ *sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce{
    return func(c sourcePrettyTree)sourcePrettyBounce{return &sourcePrettyDone{c}}
}}
func sourcePrettyText(t string)*sourcePrettyDoc{
    if t==""{return sourcePrettyNilDoc}
    return &sourcePrettyDoc{apply:func(_ *sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce{
        l:=sourcePrettyLength(t)
        outText:=sourcePrettyOutGroup(func(_ bool)func(sourcePrettyOut)sourcePrettyBounce{
            return func(c sourcePrettyOut)sourcePrettyBounce{
                return sourcePrettyStep(func()sourcePrettyOut{
                    return func(r int32)sourcePrettyBounce{
                        return &sourcePrettyCall{func()sourcePrettyBounce{
                            return sourcePrettyBounceMap(c(r-l),func(t2 any)any{
                                return sourcewriterlist.Cons(t,t2.(sourcewriterlist.List[string]))
                            })
                        }}
                    }
                })
            }
        })
        return func(c sourcePrettyTree)sourcePrettyBounce{return sourcePrettyScan(l,outText,c)}
    }}
}
func sourcePrettyLine(repl string)*sourcePrettyDoc{
    return &sourcePrettyDoc{apply:func(iw *sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce{
        i,w:=iw.i,iw.w
        outLine:=sourcePrettyOutGroup(func(h bool)func(sourcePrettyOut)sourcePrettyBounce{
            return func(c sourcePrettyOut)sourcePrettyBounce{
                return &sourcePrettyDone{sourcePrettyOut(func(r int32)sourcePrettyBounce{
                    if h{
                        return &sourcePrettyCall{func()sourcePrettyBounce{
                            return sourcePrettyBounceMap(c(r-sourcePrettyLength(repl)),func(t any)any{
                                return sourcewriterlist.Cons(repl,t.(sourcewriterlist.List[string]))
                            })
                        }}
                    }
                    return &sourcePrettyCall{func()sourcePrettyBounce{
                        return sourcePrettyBounceMap(c(w-i),func(t any)any{
                            if i<0{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter negative indent"})}
                            spaces:=strings.Repeat(" ",int(i))
                            tail:=sourcewriterlist.Cons(spaces,t.(sourcewriterlist.List[string]))
                            return sourcewriterlist.Cons("\n",tail)
                        })
                    }}
                })}
            }
        })
        return func(c sourcePrettyTree)sourcePrettyBounce{return sourcePrettyScan(1,outLine,c)}
    }}
}
func sourcePrettyGroup(d *sourcePrettyDoc)*sourcePrettyDoc{
    return &sourcePrettyDoc{apply:func(iw *sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce{
        return func(c sourcePrettyTree)sourcePrettyBounce{
            return &sourcePrettyCall{func()sourcePrettyBounce{
                return sourcePrettyBounceMap(d.apply(iw)(sourcePrettyLeave(c)),func(value any)any{
                    t:=value.(sourcePrettyTree)
                    return sourcePrettyTree(func(p int32)func(sourcePrettyQueue)sourcePrettyBounce{
                        return func(dq sourcePrettyQueue)sourcePrettyBounce{
                            next:=t(p)
                            empty:=sourcePrettyOutGroup(func(_ bool)func(sourcePrettyOut)sourcePrettyBounce{
                                return func(c sourcePrettyOut)sourcePrettyBounce{return &sourcePrettyDone{c}}
                            })
                            return next(dq.Append(&sourcePrettyQueuePair{p,empty}))
                        }
                    })
                })
            }}
        }
    }}
}
func sourcePrettyNest(j int32,d *sourcePrettyDoc)*sourcePrettyDoc{
    return &sourcePrettyDoc{apply:func(iw *sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce{
        i,w:=iw.i,iw.w
        return d.apply(&sourcePrettyIW{i+j,w})
    }}
}
func sourcePrettyLayout(w int32,d *sourcePrettyDoc)string{
    // Original actual curried root continuation and step Seq[String]().
    initial:=d.apply(&sourcePrettyIW{0,w})
    end:=sourcePrettyTree(func(_ int32)func(sourcePrettyQueue)sourcePrettyBounce{
        return func(_ sourcePrettyQueue)sourcePrettyBounce{
            return sourcePrettyStep(func()sourcePrettyOut{
                return func(_ int32)sourcePrettyBounce{return &sourcePrettyDone{sourcewriterlist.Nil[string]()}}
            })
        }
    })
    res:=sourcePrettyBounceFlatMap(initial(end),func(t any)sourcePrettyBounce{
        return sourcePrettyBounceFlatMap(t.(sourcePrettyTree)(0)(sourcePrettyEmptyQueue()),func(t2 any)sourcePrettyBounce{
            return sourcePrettyYieldIdentity(t2.(sourcePrettyOut)(w))
        })
    })
    layout:=sourcePrettyBounceRun(res).(sourcewriterlist.List[string])
    // Actual mkString of retained List, Java backing held; source
    // string concatenation order, no alternate layout algorithm.
    var out strings.Builder
    layout.Each(func(s string){out.WriteString(s)})
    return out.String()
}
