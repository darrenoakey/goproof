// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/ResourceDescriptions.scala

package silicon

import (
	"math/big"

	"gobra-direct/viper/rt"
)

/**
 * A resource description contains the assumptions that are added at several points during verificaton.
 * <ul>
 *   <li>Instance properties are assumed when a new chunk is added to the heap. They describe properties of single chunks
 *   and may contain the <code>This()</code> literal. </li>
 *   <li>Static properties are also assumed when a new chunk is added to the heap. They descripe properties of the whole heap
 *   and are not allowed to contain the <code>This()</code> literal.</li>
 *   <li>Delayed properties are static properties that are only assumed after a state consolidation.</li>
 *   <li>The flag withPermUpperBounds determines if properties that set upper bounds for permission amounts should
 *   be included.</li>
 *  </ul>
 */
type ResourceDescription interface {
	Is_ResourceDescription()
	InstanceProperties(withPermUpperBounds bool) []*Property
	DelayedProperties(withPermUpperBounds bool) []*Property
}

type BasicDescription interface {
	ResourceDescription
	Is_BasicDescription()
	PermAtLeastZero() *Property
	ValNeqImpliesLocNeq() *Property
}

// BasicDescriptionBase holds the concrete members of the abstract class BasicDescription.
type BasicDescriptionBase struct {
 sourceDescription *sourceResourceDescriptionOwner
	rt.SelfHolder
}

func (*BasicDescriptionBase) Is_BasicDescription() {}

func (b *BasicDescriptionBase) InstanceProperties(withPermUpperBounds bool) []*Property { b.requireOrdinaryResourceDescription();
	return []*Property{b.self().PermAtLeastZero()}
}

func (b *BasicDescriptionBase) DelayedProperties(withPermUpperBounds bool) []*Property { b.requireOrdinaryResourceDescription();
	return []*Property{b.self().ValNeqImpliesLocNeq()}
}

func (b *BasicDescriptionBase) self() BasicDescription { return b.Self().(BasicDescription) }

func (b *BasicDescriptionBase) PermAtLeastZero() *Property { b.requireOrdinaryResourceDescription();
	description := "Permissions are non-negative"
	return NewProperty(NewGreaterThanEquals(NewPermissionAccess(NewThis()), NewPermissionLiteral(big.NewInt(0), big.NewInt(1))), "permAtLeastZero", description)
}

func (b *BasicDescriptionBase) ValNeqImpliesLocNeq() *Property { b.requireOrdinaryResourceDescription();
	c1 := NewChunkVariable("c1")
	c2 := NewChunkVariable("c2")
	noPerm := NewPermissionLiteral(big.NewInt(0), big.NewInt(1))
	permNonZero := NewPropertyAnd(NewGreaterThan(NewPermissionAccess(c1), noPerm), NewGreaterThan(NewPermissionAccess(c2), noPerm))
	condition := NewPropertyAnd(permNonZero, NewPropertyNot(NewPropertyEquals[Value](NewValueAccess(c1), NewValueAccess(c2))))
	expression := NewForEach([]*ChunkVariable{c1, c2}, NewCheck[Boolean](condition, NewPropertyNot(NewPropertyEquals[Argument](NewArgumentAccess(c1), NewArgumentAccess(c2))), NewTrue()))
	description := "Different values imply different arguments"
	return NewProperty(expression, "valNeqImpliesLocNeq", description)
}

// PredicateDescription is the class PredicateDescription.
type PredicateDescription struct {
	BasicDescriptionBase
}

var _ BasicDescription = &PredicateDescription{}

func NewPredicateDescription() *PredicateDescription {
	x := &PredicateDescription{}
	x.InitSelf(x)
	return x
}

func (*PredicateDescription) Is_ResourceDescription() {}

func (x *PredicateDescription) String() string { return "Predicate" }

// FieldDescription is the class FieldDescription.
type FieldDescription struct {
	BasicDescriptionBase
}

var _ BasicDescription = &FieldDescription{}

func NewFieldDescription() *FieldDescription {
	x := &FieldDescription{}
	x.InitSelf(x)
	return x
}

func (*FieldDescription) Is_ResourceDescription() {}

func (x *FieldDescription) InstanceProperties(withPermUpperBounds bool) []*Property { x.requireOrdinaryResourceDescription();
	if withPermUpperBounds {
		return []*Property{x.PermAtLeastZero(), x.PermAtMostOne(), x.PermImpliesNonNull()}
	}
	return []*Property{x.PermAtLeastZero(), x.PermImpliesNonNull()}
}

func (x *FieldDescription) DelayedProperties(withPermUpperBounds bool) []*Property { x.requireOrdinaryResourceDescription();
	if withPermUpperBounds {
		return []*Property{x.PermUpperBoundDiseq(), x.ValNeqImpliesLocNeq()}
	}
	return []*Property{x.ValNeqImpliesLocNeq()}
}

func (x *FieldDescription) PermAtMostOne() *Property { x.requireOrdinaryResourceDescription();
	description := "Field permissions are at most one"
	return NewProperty(NewLessThanEquals(NewPermissionAccess(NewThis()), NewPermissionLiteral(big.NewInt(1), big.NewInt(1))), "permAtMostOne", description)
}

func (x *FieldDescription) PermImpliesNonNull() *Property { x.requireOrdinaryResourceDescription();
	exp := NewPropertyImplies(NewGreaterThan(NewPermissionAccess(NewThis()), NewPermissionLiteral(big.NewInt(0), big.NewInt(1))), NewPropertyNot(NewPropertyEquals[Argument](NewArgumentAccess(NewThis()), NewNull())))
	return NewProperty(exp, "permImpliesNonNull", "Permission implies non-null receiver")
}

func (x *FieldDescription) PermUpperBoundDiseq() *Property { x.requireOrdinaryResourceDescription();
	c1 := NewChunkVariable("c1")
	c2 := NewChunkVariable("c2")
	perm1 := NewPermissionAccess(c1)
	perm2 := NewPermissionAccess(c2)
	greaterThan := NewGreaterThan(NewPropertyPlus(perm1, perm2), NewPermissionLiteral(big.NewInt(1), big.NewInt(1)))
	neq := NewPropertyNot(NewPropertyEquals[Argument](NewArgumentAccess(c1), NewArgumentAccess(c2)))
	description := "Permission sum greater than one implies non-equal receivers"
	return NewProperty(NewForEach([]*ChunkVariable{c1, c2}, NewCheck[Boolean](greaterThan, neq, NewTrue())), "permUpperBoundDiseq", description)
}

func (x *FieldDescription) String() string { return "Field" }

// MagicWandDescription is the class MagicWandDescription.
type MagicWandDescription struct {
 sourceDescription *sourceResourceDescriptionOwner
	rt.SelfHolder
}

var _ ResourceDescription = &MagicWandDescription{}

func NewMagicWandDescription() *MagicWandDescription {
	x := &MagicWandDescription{}
	x.InitSelf(x)
	return x
}

func (*MagicWandDescription) Is_ResourceDescription() {}

func (x *MagicWandDescription) InstanceProperties(withPermUpperBounds bool) []*Property { x.requireOrdinaryResourceDescription();
	return []*Property{x.PermAtLeastZero()}
}

func (x *MagicWandDescription) DelayedProperties(withPermUpperBounds bool) []*Property { x.requireOrdinaryResourceDescription();
	return []*Property{}
}

func (x *MagicWandDescription) PermAtLeastZero() *Property { x.requireOrdinaryResourceDescription();
	description := "Permissons are non-negative"
	return NewProperty(NewGreaterThanEquals(NewPermissionAccess(NewThis()), NewPermissionLiteral(big.NewInt(0), big.NewInt(1))), "permAtLeastZero", description)
}

func (x *MagicWandDescription) String() string { return "Magic Wand" }
