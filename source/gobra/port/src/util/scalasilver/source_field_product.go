// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned Silver Program.scala354: Field(name,typ)(pos,info,errT).
// The generated case-class equality/hash uses only the first list;
// the lazy check and the second metadata list are not product fields.
package scalasilver

import vpr "gobra-direct/viper/silver"

// Preserve the Gobra caller's admitted Type law rather than applying the
// narrower Trigger key domain. Both use the same original Field product.
func SourceFieldEqual(a,b *vpr.Field)(bool,bool){
    return vpr.SourceFieldProductEqual(a,b,SourceTypeEqual)
}
func SourceFieldHash(a *vpr.Field)(uint32,bool){
    return vpr.SourceFieldProductHash(a,SourceTypeHash)
}

// Actual generated Silver Field references, not structural comparison.
func SourceFieldSame(a,b *vpr.Field)(bool,bool){
    if a==nil||b==nil{return false,false}
    return a==b,true
}
