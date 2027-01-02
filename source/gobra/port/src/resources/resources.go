// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Package resources holds Gobra's src/main/resources, which the JVM version reads through its class loader.
package resources

import "embed"

// FS has the paths of the class path, e.g. "builtin/builtin.gobra".
//
//go:embed builtin stubs noaxioms
var FS embed.FS
