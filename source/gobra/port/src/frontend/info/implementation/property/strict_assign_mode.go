// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/property/StrictAssignMode.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package property

// AssignMode describes how right-hand values map to left-hand positions.
type AssignMode int

const (
	Single AssignMode = iota
	Multi
	Variadic
	Error
)

// StrictAssignMode classifies an assignment with at least one left-hand slot.
func StrictAssignMode(left, right int) AssignMode {
	if left > 0 && left == right {
		return Single
	}
	if left > right && right == 1 {
		return Multi
	}
	// left - 1 == right when no argument is passed in the place of the variadic parameter
	if 0 < left && left-1 <= right {
		return Variadic
	}
	return Error
}

// NonStrictAssignMode also accepts an empty assignment (zero to zero).
func NonStrictAssignMode(left, right int) AssignMode {
	if left >= 0 && left == right {
		return Single
	}
	if left > right && right == 1 {
		return Multi
	}
	// left - 1 == right when no argument is passed in the place of the variadic parameter
	if 0 < left && left-1 <= right {
		return Variadic
	}
	return Error
}
