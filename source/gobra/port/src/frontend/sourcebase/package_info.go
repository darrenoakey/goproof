// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Source.scala, PackageInfo.
package sourcebase

import (
	"strconv"
	"sync"
	"unicode/utf16"
)

type PackageInfo struct {
	UniquePath  string
	Name        string
	IsBuiltIn   bool
	id          string
	viperID     string
	viperIDOnce sync.Once
}

func NewPackageInfo(uniquePath, name string, isBuiltIn bool) *PackageInfo {
	return &PackageInfo{UniquePath: uniquePath, Name: name, IsBuiltIn: isBuiltIn, id: uniquePath + " - " + name}
}
func (p *PackageInfo) ID() string { return p.id }
func (p *PackageInfo) ViperID() string {
	p.viperIDOnce.Do(func() { p.viperID = NamesHash(p.id) })
	return p.viperID
}
func (p *PackageInfo) Equals(other any) bool {
	q, ok := other.(*PackageInfo)
	return ok && q != nil && p.id == q.id
}
func (p *PackageInfo) HashCode() int32 {
	var hash int32
	for _, c := range utf16.Encode([]rune(p.id)) {
		hash = 31*hash + int32(c)
	}
	// Objects.hash copies the string hash into a one-element array; initial hash is 1.
	return 31 + hash
}

// NamesHash corresponds to Names.hash: Scala's noncryptographic
// MurmurHash3.stringHash followed by hexadecimal formatting.
func NamesHash(s string) string {
	cs := utf16.Encode([]rune(s))
	h := uint32(0xf7ca7fd2)
	i := 0
	for ; i+1 < len(cs); i += 2 {
		data := uint32(cs[i])<<16 | uint32(cs[i+1])
		h = mix(h, data)
	}
	if i < len(cs) {
		h = mixLast(h, uint32(cs[i]))
	}
	h ^= uint32(len(cs))
	h ^= h >> 16
	h *= 0x85ebca6b
	h ^= h >> 13
	h *= 0xc2b2ae35
	h ^= h >> 16
	return strconv.FormatUint(uint64(h), 16)
}
func mixLast(h, data uint32) uint32 {
	k := data * 0xcc9e2d51
	k = k<<15 | k>>17
	k *= 0x1b873593
	return h ^ k
}
func mix(h, data uint32) uint32 {
	h = mixLast(h, data)
	h = h<<13 | h>>19
	return h*5 + 0xe6546b64
}
