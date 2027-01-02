// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/Resources.scala

package silicon

import (
	"gobra-direct/viper/rt"
)

type ResourcesT struct {
	resourceDescriptions rt.Lazy[rt.Map[ResourceID, ResourceDescription]]
}

var Resources = &ResourcesT{}

// resourceDescriptions: val resourceDescriptions: Map[ResourceID, ResourceDescription]
func (x *ResourcesT) ResourceDescriptions() rt.Map[ResourceID, ResourceDescription] {
	return x.resourceDescriptions.Get(func() rt.Map[ResourceID, ResourceDescription] {
		return rt.MapOf(
			rt.T2[ResourceID, ResourceDescription](PredicateID, NewPredicateDescription()),
			rt.T2[ResourceID, ResourceDescription](FieldID, NewFieldDescription()),
			rt.T2[ResourceID, ResourceDescription](MagicWandID, NewMagicWandDescription()),
		)
	})
}

type ResourceID interface {
	Is_ResourceID()
}

type BaseID interface {
	ResourceID
	Is_BaseID()
}

// PredicateIDT: case object PredicateID extends BaseID
type PredicateIDT struct {
	_ byte
}

var PredicateID = newPredicateID()

func newPredicateID() *PredicateIDT {
	x := &PredicateIDT{}
	return x
}

func (*PredicateIDT) Is_ResourceID()        {}
func (*PredicateIDT) Is_BaseID()            {}
func (*PredicateIDT) ProductPrefix() string { return "PredicateID" }
func (*PredicateIDT) ProductElements() []any {
	return nil
}

// FieldIDT: case object FieldID extends BaseID
type FieldIDT struct {
	_ byte
}

var FieldID = newFieldID()

func newFieldID() *FieldIDT {
	x := &FieldIDT{}
	return x
}

func (*FieldIDT) Is_ResourceID()         {}
func (*FieldIDT) Is_BaseID()             {}
func (*FieldIDT) ProductPrefix() string  { return "FieldID" }
func (*FieldIDT) ProductElements() []any { return nil }

// MagicWandIDT: case object MagicWandID extends ResourceID
type MagicWandIDT struct {
	_ byte
}

var MagicWandID = newMagicWandID()

func newMagicWandID() *MagicWandIDT {
	x := &MagicWandIDT{}
	return x
}

func (*MagicWandIDT) Is_ResourceID()         {}
func (*MagicWandIDT) ProductPrefix() string  { return "MagicWandID" }
func (*MagicWandIDT) ProductElements() []any { return nil }
