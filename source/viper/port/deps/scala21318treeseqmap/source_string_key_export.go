// Selected actual retained String source occurrence access for
// JDK collection callsites. No input identity inferred from raw text.
package scala21318treeseqmap

func SourceTreeSeqKeyKnown(key SourceTreeSeqKey)bool{return key.valid()}
func SourceTreeSeqKeyText(key SourceTreeSeqKey)(string,bool){return key.text,key.valid()}
func SourceTreeSeqKeySame(a,b SourceTreeSeqKey)(bool,bool){return stringSame(a,b)}
func SourceTreeSeqKeyEqual(a,b SourceTreeSeqKey)(bool,bool){return stringEqual(a,b)}
// Logical Java String.hashCode value only; actual String cached field,
// coder and physical invocation remain separately qualified.
func SourceTreeSeqKeyLogicalHash(key SourceTreeSeqKey)(uint32,bool){return stringHash(key)}
