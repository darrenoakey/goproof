// Actual selected retained map/set source law access. No native promotion.
package scalachamp
func(m Map[K,V])SourceKeyOps()(*Ops[K],bool){if !m.Valid(){return nil,false};return m.ops.keys,true}
func(m Map[K,V])SourceMapOps()(*MapOps[K,V],bool){if !m.Valid(){return nil,false};return m.ops,true}
func(s Set[A])SourceOpsMatches(o *Ops[A])bool{return s.Valid()&&s.ops==o}
