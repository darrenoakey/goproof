// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala23–57/245 actual sealed Bounce case classes,
// source fresh Left/Right resume and original by-name step.
package silver
type sourcePrettyBounce interface{sourcePrettyBounceMarker()}
type sourcePrettyCall struct{k func()sourcePrettyBounce}
func(*sourcePrettyCall)sourcePrettyBounceMarker(){}
type sourcePrettyDone struct{result any}
func(*sourcePrettyDone)sourcePrettyBounceMarker(){}
type sourcePrettyFlatMap struct{a sourcePrettyBounce;f func(any)sourcePrettyBounce}
func(*sourcePrettyFlatMap)sourcePrettyBounceMarker(){}
type sourcePrettyResume interface{sourcePrettyResumeMarker()}
type sourcePrettyLeft struct{k func()sourcePrettyBounce}
func(*sourcePrettyLeft)sourcePrettyResumeMarker(){}
type sourcePrettyRight struct{value any}
func(*sourcePrettyRight)sourcePrettyResumeMarker(){}
func sourcePrettyBounceFlatMap(a sourcePrettyBounce,f func(any)sourcePrettyBounce)sourcePrettyBounce{
    switch x:=a.(type){
    case *sourcePrettyFlatMap:
        prior,g:=x.a,x.f
        return &sourcePrettyFlatMap{prior,func(v any)sourcePrettyBounce{return sourcePrettyBounceFlatMap(g(v),f)}}
    default:return &sourcePrettyFlatMap{a,f}
    }
}
func sourcePrettyBounceMap(a sourcePrettyBounce,f func(any)any)sourcePrettyBounce{
    return sourcePrettyBounceFlatMap(a,func(v any)sourcePrettyBounce{return &sourcePrettyDone{f(v)}})
}
func sourcePrettyBounceResume(a sourcePrettyBounce)sourcePrettyResume{
    // Actual self-tail-recursive resume, only calling source k when
    // runT demands Left. No eager flatten of a suspended Call.
    for{
        switch x:=a.(type){
        case *sourcePrettyDone:return &sourcePrettyRight{x.result}
        case *sourcePrettyCall:return &sourcePrettyLeft{x.k}
        case *sourcePrettyFlatMap:
            f:=x.f
            switch first:=x.a.(type){
            case *sourcePrettyDone:a=f(first.result)
            case *sourcePrettyCall:
                k:=first.k
                return &sourcePrettyLeft{func()sourcePrettyBounce{return sourcePrettyBounceFlatMap(k(),f)}}
            case *sourcePrettyFlatMap:
                b,g:=first.a,first.f
                a=sourcePrettyBounceFlatMap(b,func(v any)sourcePrettyBounce{return sourcePrettyBounceFlatMap(g(v),f)})
            default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter Bounce.resume first"})
            }
        default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter Bounce.resume"})
        }
    }
}
func sourcePrettyBounceRun(a sourcePrettyBounce)any{
    for{
        switch resumed:=sourcePrettyBounceResume(a).(type){
        case *sourcePrettyLeft:a=resumed.k()
        case *sourcePrettyRight:return resumed.value
        default:panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter Bounce.runT"})
        }
    }
}
func sourcePrettyStep[A any](a func()A)sourcePrettyBounce{
    // Original call-by-name step(a) = Call(() => Done(a)).
    return &sourcePrettyCall{func()sourcePrettyBounce{return &sourcePrettyDone{a()}}}
}
