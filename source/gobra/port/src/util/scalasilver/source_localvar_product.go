// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Pinned Silver 0fc31d20b3e1ed40fc0bc39680f97e594be1dc74
// Expression.scala745, Program.scala543: actual LocalVar / LocalVarDecl
// first-list products and separate metadata. Outline's immutable Set and
// List.distinct need the LocalVar value law, not EntityHash or pointer hash.
// This is an independently bounded product prerequisite only.
package scalasilver

import vpr "gobra-direct/viper/silver"

// Existing Gobra API retains one concrete source key law in Silver.
// No generic runtime operation or collection traversal has changed.
func SourceLocalVarAdmitted(a *vpr.LocalVar)bool{return vpr.SourceLocalVarAdmitted(a)}
func SourceLocalVarEqual(a,b *vpr.LocalVar)(bool,bool){return vpr.SourceLocalVarEqual(a,b)}
func SourceLocalVarSame(a,b *vpr.LocalVar)(bool,bool){return vpr.SourceLocalVarSame(a,b)}
func SourceLocalVarHash(a *vpr.LocalVar)(uint32,bool){return vpr.SourceLocalVarHash(a)}
func SourceLocalVarDeclarationTypeEqual(d *vpr.LocalVarDecl,l *vpr.LocalVar)(bool,bool){return vpr.SourceLocalVarDeclarationTypeEqual(d,l)}
