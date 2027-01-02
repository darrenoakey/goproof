// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Ordinary TypeInfoImpl, PositionManager and NumBase object identity hash.
// This is the existing receiver product's one lazy seed, moved below AST
// and implementation so both can use the exact same native source law.
package util

import (
    "hash/maphash"
    "sync"
)

// One lazily initialized process seed, not a map of owners or an identity
// table. It retains no source object, and importing this package does not
// initialize the seed. maphash.Comparable (Go >= 1.24) supplies stable
// hashes for equal comparable references with the same seed; caller
// truncation to a Scala Int admits collisions as Object.hashCode does.
var scalaSourceObjectIdentitySeed struct {
    once sync.Once
    seed maphash.Seed
}

// ScalaSourceObjectIdentitySeed returns a copy of the single immutable
// process witness. Only source-proven concrete ordinary object carriers
// use this seed. The existing call sites retain their exact type and
// occurrence guards, and no source equality is implemented by hashing.
func ScalaSourceObjectIdentitySeed() maphash.Seed {
    scalaSourceObjectIdentitySeed.once.Do(func(){scalaSourceObjectIdentitySeed.seed=maphash.MakeSeed()})
    return scalaSourceObjectIdentitySeed.seed
}
