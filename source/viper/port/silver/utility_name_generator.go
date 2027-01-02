// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/NameGenerator.scala

package silver

import (
	"fmt"
	"regexp"
	"strings"

	"gobra-direct/viper/rt"
)

// NameGenerator is an interface for a class that can generate unique names.
type NameGenerator interface {
	Is_NameGenerator()
	// CreateUniqueIdentifier creates a different identifier every time it is called.
	CreateUniqueIdentifier(s string) string
	// CreateUnique returns a different string every time it is called. If possible, it
	// returns the input string, otherwise, it appends a number at the end.
	// If the input is a valid identifier, the output is also a valid identifier.
	// Calling this method directly would not be thread safe.
	CreateUnique(s string) string
	// CreateIdentifier takes an arbitrary string and returns a valid identifier that
	// resembles that string. Special characters are replaced or removed.
	CreateIdentifier(s string) string
	// CreateSubContext returns a sub context for names. The names within that context can not conflict with
	// names in the global context, but there may be several subcontexts with names which
	// conflict whith each other.
	CreateSubContext() NameGenerator
}

// DefaultNameGenerator is the default implementation for the name generator.
type DefaultNameGenerator interface {
	NameGenerator
	Is_DefaultNameGenerator()
	GlobalContext() *NameContext
	// Separator is the string used to separate the preferred identifier from the number postfix.
	Separator() string
	// DefaultIdent is the default identifier that is used in case of empty identifiers.
	DefaultIdent() string
	// FirstCharacter is a regular expression that matches any character allowed as a first char in a valid
	// identifier.
	FirstCharacter() *regexp.Regexp
	// OtherCharacter is a regular expression that matches the characters allowed (except in the first position).
	OtherCharacter() *regexp.Regexp
	// ReservedNames is a set of names which are forbidden as valid identifiers.
	ReservedNames() rt.Set[string]
	// ReplaceableLetters are special letters that can be replaced with a specific string inside identifiers.
	ReplaceableLetters() map[rune]string
}

// DefaultNameGeneratorBase holds the state and default behaviour of the DefaultNameGenerator trait.
type DefaultNameGeneratorBase struct {
	rt.SelfHolder
	globalContext      *NameContext
	replaceableLetters rt.Lazy[map[rune]string]
}

// InitDefaultNameGeneratorBase initialises the trait base with its self reference.
func (b *DefaultNameGeneratorBase) InitDefaultNameGeneratorBase(self DefaultNameGenerator) {
	b.InitSelf(self)
	b.globalContext = NewNameContext(self, nil)
}

func (*DefaultNameGeneratorBase) Is_NameGenerator()        {}
func (*DefaultNameGeneratorBase) Is_DefaultNameGenerator() {}

// GlobalContext is the global name context.
func (b *DefaultNameGeneratorBase) GlobalContext() *NameContext { return b.globalContext }

// DefaultIdent is the default identifier that is used in case of empty identifiers.
func (*DefaultNameGeneratorBase) DefaultIdent() string { return "v" }

// ReplaceableLetters are special letters that can be replaced with a specific string inside identifiers.
func (b *DefaultNameGeneratorBase) ReplaceableLetters() map[rune]string {
	return b.replaceableLetters.Get(func() map[rune]string {
		return map[rune]string{
			'Α': "Alpha",
			'Β': "Beta",
			'Γ': "Gamma",
			'Δ': "Delta",
			'Ε': "Epsilon",
			'Ζ': "Zeta",
			'Η': "Eta",
			'Θ': "Theta",
			'Ι': "Iota",
			'Κ': "Kappa",
			'Λ': "Lambda",
			'Μ': "My",
			'Ν': "Ny",
			'Ξ': "Xi",
			'Ο': "Omikron",
			'Π': "Pi",
			'Ρ': "Rho",
			'Σ': "Sigma",
			'Τ': "Tau",
			'Υ': "Ypsilon",
			'Φ': "Phi",
			'Χ': "Chi",
			'Ψ': "Psi",
			'Ω': "Omega",
			'α': "alpha",
			'β': "beta",
			'γ': "gamma",
			'δ': "delta",
			'ε': "epsilon",
			'ζ': "zeta",
			'η': "eta",
			'θ': "theta",
			'ι': "iota",
			'κ': "kappa",
			'λ': "lambda",
			'μ': "my",
			'ν': "ny",
			'ξ': "xi",
			'ο': "omikron",
			'π': "pi",
			'ρ': "rho",
			'ς': "varsigma",
			'σ': "sigma",
			'τ': "tau",
			'υ': "ypsilon",
			'φ': "phi",
			'χ': "chi",
			'ψ': "psi",
			'ω': "omega",
			'+': "plus",
			'-': "minus",
			'*': "times",
			'/': "divided",
			'%': "mod",
			'!': "bang",
			'<': "less",
			'>': "greater",
			'=': "eq",
		}
	})
}

// CreateUniqueIdentifier delegates to the global context.
func (b *DefaultNameGeneratorBase) CreateUniqueIdentifier(s string) string {
	return b.globalContext.CreateUniqueIdentifier(s)
}

// CreateUnique delegates to the global context.
func (b *DefaultNameGeneratorBase) CreateUnique(s string) string {
	return b.globalContext.CreateUnique(s)
}

// CreateIdentifier is the default body of createIdentifier; overriding classes call it through the self reference.
func (b *DefaultNameGeneratorBase) CreateIdentifier(input string) string {
	return DefaultNameGenerator_CreateIdentifier(b.Self().(DefaultNameGenerator), input)
}

// DefaultNameGenerator_CreateIdentifier is the body of DefaultNameGenerator.createIdentifier.
// It reads the overridable members (firstCharacter, otherCharacter, reservedNames, ...) through self.
func DefaultNameGenerator_CreateIdentifier(self DefaultNameGenerator, input string) string {
	if input == "" {
		return self.DefaultIdent()
	}
	var builder strings.Builder
	runes := []rune(input)
	first := runes[0]
	if !self.FirstCharacter().MatchString(string(first)) && !hasReplaceable(self, first) {
		builder.WriteString(self.DefaultIdent())
	}
	for _, c := range runes {
		if self.OtherCharacter().MatchString(string(c)) {
			builder.WriteRune(c)
		} else if r, ok := self.ReplaceableLetters()[c]; ok {
			builder.WriteString(r)
		}
	}
	res := builder.String()
	for self.ReservedNames().Contains(res) {
		res = self.DefaultIdent() + res
	}
	return res
}

// CreateSubContext delegates to the global context.
func (b *DefaultNameGeneratorBase) CreateSubContext() NameGenerator {
	return b.globalContext.CreateSubContext()
}

// NameContext is a context inside which the names have to be unique. They also have to be unique within all enclosing contexts,
// but there might be independent contexts which contain the same names.
type NameContext struct {
	// outer is the enclosing DefaultNameGenerator (the Scala outer instance `DefaultNameGenerator.this`).
	outer             DefaultNameGenerator
	directSubContexts []*NameContext
	identCounters     map[string]int
	contexts          []*NameContext
}

// NewNameContext creates a name context of the generator outer. enclosingContexts defaults to Nil in Scala.
func NewNameContext(outer DefaultNameGenerator, enclosingContexts []*NameContext) *NameContext {
	c := &NameContext{outer: outer, identCounters: map[string]int{}}
	c.contexts = append([]*NameContext{c}, enclosingContexts...)
	return c
}

func (*NameContext) Is_NameGenerator() {}

// subContexts is the private def subContexts.
func (c *NameContext) subContexts() []*NameContext {
	out := append([]*NameContext{}, c.directSubContexts...)
	for _, d := range c.directSubContexts {
		out = append(out, d.subContexts()...)
	}
	return out
}

// conflictingContexts is the private def conflictingContexts.
// TODO If performance is an issue, these can be cached until the next call of createSubContext().
func (c *NameContext) conflictingContexts() []*NameContext {
	return append(append([]*NameContext{}, c.contexts...), c.subContexts()...)
}

// CreateSubContext creates a sub context of this context.
func (c *NameContext) CreateSubContext() NameGenerator {
	s := NewNameContext(c.outer, c.contexts)
	c.directSubContexts = append([]*NameContext{s}, c.directSubContexts...)
	return s
}

// CreateUnique returns a different string every time it is called (see NameGenerator.createUnique).
func (c *NameContext) CreateUnique(s string) string {
	cc := c.conflictingContexts()

	exists := func(name string) bool {
		for _, x := range cc {
			if _, ok := x.identCounters[name]; ok {
				return true
			}
		}
		return false
	}

	var res string
	if !exists(s) {
		c.identCounters[s] = 0
		res = s
	} else {
		counters := make([]int, 0, len(cc))
		for _, x := range cc {
			if v, ok := x.identCounters[s]; ok {
				counters = append(counters, v)
			} else {
				counters = append(counters, -1)
			}
		}
		maxCounter := counters[0]
		for _, v := range counters[1:] {
			if v > maxCounter {
				maxCounter = v
			}
		}
		counter := maxCounter + 1
		sep := c.outer.Separator()
		newS := s + sep + fmt.Sprint(counter)
		for exists(newS) {
			counter++
			newS = s + sep + fmt.Sprint(counter)
		}
		c.identCounters[s] = counter
		c.identCounters[newS] = 0
		res = newS
	}

	return res
}

// CreateUniqueIdentifier is createUnique(createIdentifier(s)).
func (c *NameContext) CreateUniqueIdentifier(s string) string {
	return c.CreateUnique(c.CreateIdentifier(s))
}

// CreateIdentifier delegates to DefaultNameGenerator.this.createIdentifier.
func (c *NameContext) CreateIdentifier(s string) string {
	return c.outer.CreateIdentifier(s)
}

// hasReplaceable reports whether first is a key of the replaceable letters map.
func hasReplaceable(self DefaultNameGenerator, first rune) bool {
	_, ok := self.ReplaceableLetters()[first]
	return ok
}
