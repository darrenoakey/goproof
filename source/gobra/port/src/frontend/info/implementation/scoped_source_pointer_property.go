// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 UnderlyingType.scala160–171.
// Actual isPointerType property, including failed label in Boolean apply.
package implementation

import (
    "fmt"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
)
func(a *scopedAssignability)sourcePointerLikeIn(s *sourcebase.AttributeScope,t st.Type)bool{
    holds:=a.PointerLikeIn(s,t)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not is a pointer type",t)},!holds).Holds()
}
