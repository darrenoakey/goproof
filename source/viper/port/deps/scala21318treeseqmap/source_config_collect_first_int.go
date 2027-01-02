// Scala 2.13.18 original IterableOnce.scala 81e071fe,
// TreeSeqMap.scala 4eaa8487; Apache-2.0 original NOTICE.
// Selected Config String/String map collectFirst[Int] occurrence only.
package scala21318treeseqmap

import "gobra-direct/viper/deps/sourceoption"

// Original collectFirst: actual iterator, one selected applyOrElse per
// element, first non-sentinel result wins. Here None represents the
// private no-match sentinel in this exact Int-only case; matched zero
// is Some(0). Actual retained key/value source occurrences are supplied.
func SourceConfigCollectFirstInt(m *ConfigTreeSeqMap,applyOrElse func(SourceTreeSeqKey,SourceTreeSeqKey)(sourceoption.Option[int32],bool))(sourceoption.Option[int32],bool) {
    unknown:=sourceoption.Option[int32]{}
    if !m.valid() || applyOrElse==nil { return unknown,false }
    it:=m.Iterator()
    for it.HasNext() {
        pair:=it.Next()
        if !pair.valid() { return unknown,false }
        found,known:=applyOrElse(pair.key,pair.value)
        if !known || !found.Known() { return unknown,false }
        if found.IsDefined() { return found,true }
    }
    return sourceoption.None[int32](),true
}
