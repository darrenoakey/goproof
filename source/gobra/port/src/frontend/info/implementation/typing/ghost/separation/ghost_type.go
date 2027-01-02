// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/info/implementation/typing/ghost/separation/GhostType.scala.
package separation

// GhostType is the sealed family of tuple ghost-typing values.
type GhostType interface {
	isGhostType()
	IsGhost() bool
	IsIdxGhost(idx int) bool
	Length() int
	ToTuple() []bool
}

func IsGhostType() GhostType { return NewTupleGhostType([]bool{true}) }
func NotGhostType() GhostType { return NewTupleGhostType(nil) }

func Ghost(boolValue bool) GhostType {
	if boolValue {
		return IsGhostType()
	}
	return NotGhostType()
}

func GhostTuple(ghostTyping []bool) GhostType { return NewTupleGhostType(ghostTyping) }

type TupleGhostType struct {
	ghostTyping []bool
    source *sourceGhostTupleOwner
}

func NewTupleGhostType(ghostTyping []bool) *TupleGhostType {
	return &TupleGhostType{ghostTyping: cloneGhostTyping(ghostTyping)}
}

func (*TupleGhostType) isGhostType() {}
func (t *TupleGhostType) Length() int {
    if t.source!=nil {
        owner:=t.sourceOwner()
        return owner.length.Get(func()int{return len(owner.vector.values)})
    }
    return len(t.ghostTyping)
}
func (t *TupleGhostType) ToTuple() []bool {
    if t.source!=nil{return cloneGhostTyping(t.sourceOwner().vector.values)}
    return cloneGhostTyping(t.ghostTyping)
}

func (t *TupleGhostType) IsGhost() bool {
    if t.source!=nil {
        owner:=t.sourceOwner()
        return owner.isGhost.Get(func()bool{
            if len(owner.vector.values)==0{return false}
            for _,ghost:=range owner.vector.values{if ghost{return true}}
            return false
        })
    }
	for _, ghost := range t.ghostTyping {
		if ghost {
			return true
		}
	}
	return false
}

func (t *TupleGhostType) IsIdxGhost(idx int) bool {
    if t.source!=nil {
        v:=t.sourceOwner().vector
        return idx>=0 && idx<len(v.values) && v.values[idx]
    }
	return idx >= 0 && idx < len(t.ghostTyping) && t.ghostTyping[idx]
}

// Equal preserves tuple case-class value equality.
func (t *TupleGhostType) Equal(other *TupleGhostType) bool {
    if t.source!=nil{t.sourceOwner()}
    if other!=nil && other.source!=nil{other.sourceOwner()}
	if other == nil || len(t.ghostTyping) != len(other.ghostTyping) {
		return false
	}
	for i, ghost := range t.ghostTyping {
		if ghost != other.ghostTyping[i] {
			return false
		}
	}
	return true
}

func cloneGhostTyping(values []bool) []bool {
	out := make([]bool, len(values))
	copy(out, values)
	return out
}
