// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/SilNameGenerator.scala

package silver

import (
	"regexp"

	"gobra-direct/viper/rt"
)

// SilNameGenerator is a name generator for Viper.
type SilNameGenerator struct {
	DefaultNameGeneratorBase
	identFirstLetter      string
	identOtherLetterChars string
	identOtherLetter      string
	reservedNames         rt.Set[string]
	separator             string
	firstCharacter        *regexp.Regexp
	otherCharacter        *regexp.Regexp
}

// NewSilNameGenerator creates a SilNameGenerator; the trait base is initialised first.
func NewSilNameGenerator() *SilNameGenerator {
	x := &SilNameGenerator{}
	x.identFirstLetter = "[a-zA-Z$_]"
	x.identOtherLetterChars = "a-zA-Z0-9$_'"
	x.identOtherLetter = "[" + x.identOtherLetterChars + "]"
	x.reservedNames = Consistency.ReservedNames()
	x.separator = "_"
	x.firstCharacter = regexp.MustCompile(x.identFirstLetter)
	x.otherCharacter = regexp.MustCompile(x.identOtherLetter)
	x.InitDefaultNameGeneratorBase(x)
	return x
}

func (s *SilNameGenerator) IdentFirstLetter() string       { return s.identFirstLetter }
func (s *SilNameGenerator) IdentOtherLetterChars() string  { return s.identOtherLetterChars }
func (s *SilNameGenerator) IdentOtherLetter() string       { return s.identOtherLetter }
func (s *SilNameGenerator) ReservedNames() rt.Set[string]  { return s.reservedNames }
func (s *SilNameGenerator) Separator() string              { return s.separator }
func (s *SilNameGenerator) FirstCharacter() *regexp.Regexp { return s.firstCharacter }
func (s *SilNameGenerator) OtherCharacter() *regexp.Regexp { return s.otherCharacter }

// CreateIdentifier overrides createIdentifier: super.createIdentifier(input), ensuring validIdentifier.
func (s *SilNameGenerator) CreateIdentifier(input string) string {
	res := DefaultNameGenerator_CreateIdentifier(s, input)
	rt.Assert(Consistency.ValidIdentifier(res), nil)
	return res
}
