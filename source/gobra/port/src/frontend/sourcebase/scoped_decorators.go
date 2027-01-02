// Source-only candidate: Kiama 2.3.0 attribution/Decorators.scala (MPL-2.0).
package sourcebase

import (
    "fmt"
    "sync"
)

// ScopedEval and ScopedPartial take an explicit synchronous evaluation scope.
type ScopedEval[T, U any] func(*AttributeScope, T) U
type ScopedPartial[T, U any] func(*AttributeScope, T) (U, bool)

func (a *ScopedCachedAttribute[T,U]) reset() {
    a.memo.mu.Lock()
    defer a.memo.mu.Unlock()
    clear(a.memo.table)
}

func ScopedDown[T,U any](name string, d *Decorators[T], node func(T) *AttributeNode,
    defaultf ScopedEval[T,U], local ScopedPartial[T,U],
) *ScopedCachedAttribute[T,U] {
    a := &ScopedCachedAttribute[T,U]{Name:name, Node:node}
    a.Compute = func(s *AttributeScope, t T) U {
        if u, ok := local(s,t); ok {
            return u
        }
        if parents := d.tree.Parent().Apply(t); len(parents) == 1 {
            return a.ApplyIn(s,parents[0])
        }
        return defaultf(s,t)
    }
    return a
}

func ScopedAtRoot[T,U any](d *Decorators[T], node func(T) *AttributeNode,
    root ScopedEval[T,U],
) *ScopedCachedAttribute[T,U] {
    return ScopedDown("down", d, node, root,
        func(*AttributeScope,T) (U,bool) { var zero U; return zero,false })
}

func ScopedDownDefault[T,U any](d *Decorators[T], node func(T) *AttributeNode,
    fallback func(*AttributeScope) U, local ScopedPartial[T,U],
) *ScopedCachedAttribute[T,U] {
    return ScopedDown("down", d, node,
        func(s *AttributeScope, _ T) U { return fallback(s) }, local)
}

func ScopedDownErr[T,U any](d *Decorators[T], node func(T) *AttributeNode,
    local ScopedPartial[T,U],
) *ScopedCachedAttribute[T,U] {
    return ScopedDown("down", d, node, func(*AttributeScope,T) U {
        panic("downErr: function is not defined on path to root")
    }, local)
}

func ScopedDownOpt[T,U any](d *Decorators[T], node func(T) *AttributeNode,
    local ScopedPartial[T,U],
) *ScopedCachedAttribute[T,Option[U]] {
    return ScopedDown("down",d,node,func(*AttributeScope,T) Option[U] { return Option[U]{} },
        func(s *AttributeScope,t T) (Option[U],bool) {
            u,ok := local(s,t)
            if ok { return Option[U]{Value:u,Defined:true},true }
            return Option[U]{},false
        })
}

type ScopedChain[T,U any] struct {
    In ScopedEval[T,U]
    Out ScopedEval[T,U]
}
func (c ScopedChain[T,U]) ApplyIn(s *AttributeScope,t T) U { return c.Out(s,t) }

func NewScopedChain[T,U any](d *Decorators[T], node func(T) *AttributeNode,
    inupdate func(ScopedEval[T,U]) ScopedPartial[T,U],
    outupdate func(ScopedEval[T,U]) ScopedPartial[T,U],
) ScopedChain[T,U] {
    in := &ScopedCachedAttribute[T,U]{Name:"chain.in",Node:node}
    out := &ScopedCachedAttribute[T,U]{Name:"chain.out",Node:node}
    indflt := func(s *AttributeScope,t T) U {
        if p := d.tree.Prev().Apply(t); len(p) == 1 {
            return out.ApplyIn(s,p[0])
        }
        if p := d.tree.Parent().Apply(t); len(p) == 1 {
            return in.ApplyIn(s,p[0])
        }
        in.reset()
        out.reset()
        panic(fmt.Sprintf("chain root of tree reached at %v",t))
    }
    outdflt := func(s *AttributeScope,t T) U {
        if child := d.tree.LastChild().Apply(t); len(child) == 1 {
            return out.ApplyIn(s,child[0])
        }
        // Reentrant same-node, different attribute. Same scope is mandatory.
        return in.ApplyIn(s,t)
    }
    // Scala's lazy val infunc and outfunc initialize only when their
    // respective attributes are requested; a failed initializer is retryable.
    infunc := lazyScopedPartial(func() ScopedPartial[T,U] { return inupdate(indflt) })
    outfunc := lazyScopedPartial(func() ScopedPartial[T,U] { return outupdate(outdflt) })
    in.Compute = func(s *AttributeScope,t T) U {
        if u,ok := infunc(s,t); ok { return u }
        return indflt(s,t)
    }
    out.Compute = func(s *AttributeScope,t T) U {
        if u,ok := outfunc(s,t); ok { return u }
        return outdflt(s,t)
    }
    return ScopedChain[T,U]{In:in.ApplyIn,Out:out.ApplyIn}
}

func lazyScopedPartial[T,U any](makePartial func() ScopedPartial[T,U]) ScopedPartial[T,U] {
    var mu sync.Mutex
    var p ScopedPartial[T,U]
    var initialized bool
    get := func() ScopedPartial[T,U] {
        mu.Lock()
        defer mu.Unlock()
        if !initialized {
            p = makePartial()
            initialized = true
        }
        return p
    }
    return func(s *AttributeScope,t T) (U,bool) {
        return get()(s,t)
    }
}

func ScopedChainDefault[T,U any](d *Decorators[T], node func(T) *AttributeNode) ScopedChain[T,U] {
    idf := func(f ScopedEval[T,U]) ScopedPartial[T,U] {
        return func(s *AttributeScope,t T) (U,bool) { return f(s,t),true }
    }
    return NewScopedChain(d,node,idf,idf)
}
