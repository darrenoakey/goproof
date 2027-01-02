// Logical value match for an independently retained actual source String
// key occurrence; does not construct/derive identity from raw text.
package scala21318treeseqmap
func SourceTreeSeqKeyMatches(key SourceTreeSeqKey,text string)bool{return key.valid()&&key.text==text}
