// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Selected original ScallopOption source owner retained in an existing
// native ABI value view. Source Option identity, actual typed errors and
// arbitrary projections are held. No ordinary value/default substituted.
package silver

import "gobra-direct/viper/deps/scallop"

// The wrapper retains exactly the actual source option pointer. Copying
// the native ABI value does not copy or recreate the source option/cache.
func ScopedSourceScallopValueView[A any](option *scallop.SourceScallopOption[A]) ScallopOption[A] {
    if option==nil { panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption owner unavailable"}) }
    return ScallopOption[A]{source:option}
}

// Existing native Scala Int ABI is Go int. Actual selected option is
// int32, and only scalar value reads are widened exactly to native int.
func ScopedSourceScallopIntValueView(option *scallop.SourceScallopOption[int32]) ScallopOption[int] {
    if option==nil { panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption Int owner unavailable"}) }
    return ScallopOption[int]{sourceInt:option}
}

// Explicit actual source option access for source-aware callers. A
// native rt.Option value is never manufactured from this source owner.
func(o ScallopOption[A]) ScopedSourceScallopOption()(*scallop.SourceScallopOption[A],bool) {
    return o.source,o.source!=nil && o.sourceInt==nil
}
func(o ScallopOption[A]) ScopedSourceScallopIntOption()(*scallop.SourceScallopOption[int32],bool) {
    return o.sourceInt,o.sourceInt!=nil && o.source==nil
}

func(o ScallopOption[A]) requireOrdinaryOptionProjection() {
    if o.source!=nil || o.sourceInt!=nil {
        panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption native Option/default callback projection held"})
    }
}
func(o ScallopOption[A]) sourceName() string {
    var value string
    var known bool
    if o.source!=nil && o.sourceInt==nil { value,known=o.source.Name() } else if o.sourceInt!=nil && o.source==nil { value,known=o.sourceInt.Name() }
    if !known { panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption.name unavailable"}) }
    return value
}
func(o ScallopOption[A]) sourceApply() A {
    if o.source!=nil && o.sourceInt==nil {
        value,known:=o.source.Apply()
        if known { return value }
    } else if o.sourceInt!=nil && o.source==nil {
        value,known:=o.sourceInt.Apply()
        if known {
            // Only ScopedSourceScallopIntValueView creates this case:
            // signed Scala Int32 fits the existing native int ABI.
            native,ok:=any(int(value)).(A)
            if ok { return native }
        }
    }
    panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption.apply unavailable"})
}
func(o ScallopOption[A]) sourceIsDefined() bool {
    var value,known bool
    if o.source!=nil && o.sourceInt==nil { value,known=o.source.IsDefined() } else if o.sourceInt!=nil && o.source==nil { value,known=o.sourceInt.IsDefined() }
    if !known { panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption.isDefined unavailable"}) }
    return value
}
func(o ScallopOption[A]) sourceIsSupplied() bool {
    var value,known bool
    if o.source!=nil && o.sourceInt==nil { value,known=o.source.IsSupplied() } else if o.sourceInt!=nil && o.source==nil { value,known=o.sourceInt.IsSupplied() }
    if !known { panic(SourceAnnotationInfoUnavailable{Stage:"source ScallopOption.isSupplied unavailable"}) }
    return value
}
