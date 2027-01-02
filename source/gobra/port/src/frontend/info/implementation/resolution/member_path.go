// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/resolution/MemberPath.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package resolution

import "gobra-direct/frontend/info/base"

// MemberPath mirrors sealed trait MemberPath.
type MemberPath interface {
	isMemberPath()
}

type memberPathMarker struct{}

func (memberPathMarker) isMemberPath() {}

// Underlying mirrors case object Underlying. A singleton compared by identity.
type Underlying struct{ memberPathMarker }

// Deref mirrors case object Deref.
type Deref struct{ memberPathMarker }

// Ref mirrors case object Ref.
type Ref struct{ memberPathMarker }

// Next mirrors case class Next(decl: Embbed).
type Next struct {
	memberPathMarker
	Decl *base.Embbed
}

func NewNext(decl *base.Embbed) *Next { return &Next{Decl: decl} }

// EmbeddedInterface mirrors case class EmbeddedInterface(id: String).
type EmbeddedInterface struct {
	memberPathMarker
	Id string
}

func NewEmbeddedInterface(id string) *EmbeddedInterface { return &EmbeddedInterface{Id: id} }
