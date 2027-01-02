// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// The already reviewed closed source Type law is shared so the actual
// distinct producer and other source owners never diverge in their key law.
package transformers

import (
    "gobra-direct/util/scalasilver"
    vpr "gobra-direct/viper/silver"
)

func sourceMeasureTypeEqual(a,b vpr.Type)(bool,bool){return scalasilver.SourceTypeEqual(a,b)}
func sourceMeasureTypeHash(a vpr.Type)(uint32,bool){return scalasilver.SourceTypeHash(a)}
