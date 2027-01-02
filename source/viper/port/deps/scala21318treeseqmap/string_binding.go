// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Independently expressed selected String substring identity law from
// pinned Scala StringOps.slice/take/drop and JDK21 String.substring,
// StringLatin1.newString/StringUTF16.newString. See manifest for pins.
// No translated Java implementation, raw pointer hash or string-map.
package scala21318treeseqmap

import (
    "strings"
    "unicode/utf8"
    "unicode/utf16"

    "gobra-direct/viper/deps/scalachamp"
)

type sourceStringCell struct{marker byte}
type sourceString struct{
    text string
    ref *sourceStringCell
}
var canonicalEmptyString=&sourceStringCell{marker:1}

// Only a witnessed proper substring: the source slice returns literal
// "" when empty; proper nonempty JDK substring constructs fresh String.
// Existing input String reference is never inferred from its text.
func properSubstring(text string)sourceString{
    if text==""{return sourceString{text:text,ref:canonicalEmptyString}}
    return sourceString{text:text,ref:&sourceStringCell{marker:1}}
}
func(s sourceString) valid()bool{return s.ref!=nil&&utf8.ValidString(s.text)}
func stringHash(s sourceString)(uint32,bool){
    if !s.valid(){return 0,false}
    var h uint32
    for _,c:=range utf16.Encode([]rune(s.text)){h=31*h+uint32(c)}
    return h,true
}
func stringEqual(a,b sourceString)(bool,bool){
    if !a.valid()||!b.valid(){return false,false}
    return a.text==b.text,true
}
func stringSame(a,b sourceString)(bool,bool){
    if !a.valid()||!b.valid(){return false,false}
    return a.ref==b.ref,true
}
var sourceStringOps=func()*scalachamp.Ops[sourceString]{
    ops,known:=scalachamp.NewOps(stringHash,stringEqual,stringSame)
    if !known{panic(OrderingUnavailable{"source String CHAMP domain"})}
    return ops
}()

// The concrete source Tuple2 occurrence produced by one actual
// proverConfigArgs flatMap callback. A copy is not an original tuple.
type ConfigPair struct{
    owner *ConfigPair
    key,value sourceString
}
func(p *ConfigPair) valid()bool{return p!=nil&&p.owner==p&&p.key.valid()&&p.value.valid()}

// Actual callback indexOf("="), then take(index), drop(index+1).
// The ASCII delimiter is a common UTF-8/UTF-16 boundary, and both
// slices are necessarily proper substrings (possibly empty).
func SplitConfigPair(value string)(*ConfigPair,bool){
    if !utf8.ValidString(value){panic(OrderingUnavailable{"source proverConfigArgs UTF-16 projection"})}
    index:=strings.Index(value,"=")
    if index<0{return nil,false}
    name:=properSubstring(value[:index])
    optionValue:=properSubstring(value[index+1:])
    pair:=&ConfigPair{key:name,value:optionValue}
    pair.owner=pair
    return pair,true
}
