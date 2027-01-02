// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// GhostType.scala19: original ghost(bool) selects one actual fresh
// source TupleGhostType constructor, not an arbitrary native slice.
package separation

func ScopedSourceGhost(value bool)GhostType{
    if value{return ScopedSourceIsGhost()}
    return ScopedSourceNotGhost()
}

// The actual scoped GhostTyping producers have completed the selected
// source factories/map path. Admit only that exact original retained
// TupleGhostType on return from its existing attribute cache; never
// replace it, promote an ordinary value, or force its lazy fields.
func ScopedSourceRequireGhostType(value GhostType)GhostType{
    t,ok:=value.(*TupleGhostType)
    if !ok||t==nil||t.source==nil{panic(sourceGhostVectorUnavailable{})}
    t.sourceOwner()
    return t
}
