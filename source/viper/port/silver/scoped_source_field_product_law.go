// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Pinned Silver Program.scala354 Field(name,typ)(pos,info,errT).
// Owner-neutral first-list source body; caller domain admission remains
// separate because different completed consumers admit different Types.
package silver

import "gobra-direct/viper/deps/scalavalue"

// Exact source Field case-class equality. Compare reference before value,
// then name before the caller's independently admitted Type equality.
// Metadata and derived attributes are not first-list fields.
func SourceFieldProductEqual(a,b *Field,typeEqual func(Type,Type)(bool,bool))(bool,bool){
    if a==nil||b==nil||typeEqual==nil{return false,false}
    if a==b{return true,true}
    same,known:=SourceCauseStringEqual(a.Name(),b.Name())
    if !known||!same{return same,known}
    return typeEqual(a.Typ(),b.Typ())
}

// Exact source Field case-class hashCode. Hash the first field before
// demanding the second, then use the actual Scala product prefix. The
// Type callback preserves the owner's distinct admitted Type domain.
func SourceFieldProductHash(a *Field,typeHash func(Type)(uint32,bool))(uint32,bool){
    if a==nil||typeHash==nil{return 0,false}
    name,known:=scalavalue.ScalaUTF16StringHash(a.Name())
    if !known{return 0,false}
    typ,known:=typeHash(a.Typ())
    if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("Field",name,typ)
}
