// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/Resources.scala

package silicon

import (
	"gobra-direct/viper/rt"
 "gobra-direct/viper/silver"
)

type ResourcesT struct {
 sourceResources *sourceResourcesOwner
 sourceNative bool
	resourceDescriptions rt.Lazy[rt.Map[ResourceID, ResourceDescription]]
}

var Resources = &ResourcesT{}

// resourceDescriptions: val resourceDescriptions: Map[ResourceID, ResourceDescription]
func (x *ResourcesT) ResourceDescriptions() rt.Map[ResourceID, ResourceDescription] {
 if x.sourceResources!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Resources native map held"})};x.sourceNative=true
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
 sourceResourceID *sourceResourceIDOwner
 sourceNative bool
	_ byte
}

var PredicateID = newPredicateID()

func newPredicateID() *PredicateIDT {
	x := &PredicateIDT{}
	return x
}

func (*PredicateIDT) Is_ResourceID()        {}
func (*PredicateIDT) Is_BaseID()            {}
func (x *PredicateIDT) ProductPrefix() string { sourceResourceIDNative(x);return "PredicateID" }
func (x *PredicateIDT) ProductElements() []any {
 sourceResourceIDNative(x);return nil
}

// FieldIDT: case object FieldID extends BaseID
type FieldIDT struct {
 sourceResourceID *sourceResourceIDOwner
 sourceNative bool
	_ byte
}

var FieldID = newFieldID()

func newFieldID() *FieldIDT {
	x := &FieldIDT{}
	return x
}

func (*FieldIDT) Is_ResourceID()         {}
func (*FieldIDT) Is_BaseID()             {}
func (x *FieldIDT) ProductPrefix() string { sourceResourceIDNative(x);return "FieldID" }
func (x *FieldIDT) ProductElements() []any { sourceResourceIDNative(x);return nil }

// MagicWandIDT: case object MagicWandID extends ResourceID
type MagicWandIDT struct {
 sourceResourceID *sourceResourceIDOwner
 sourceNative bool
	_ byte
}

var MagicWandID = newMagicWandID()

func newMagicWandID() *MagicWandIDT {
	x := &MagicWandIDT{}
	return x
}

func (*MagicWandIDT) Is_ResourceID()         {}
func (x *MagicWandIDT) ProductPrefix() string { sourceResourceIDNative(x);return "MagicWandID" }
func (x *MagicWandIDT) ProductElements() []any { sourceResourceIDNative(x);return nil }
