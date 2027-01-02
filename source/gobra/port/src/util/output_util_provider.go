// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra util/OutputUtil.scala, with a separately scoped default Unix lexical adapter.
package util

import (
	"strings"
	"unicode/utf8"
)

// OutputPath preserves virtual dispatch of Path.getFileName and
// Path.resolveSibling(String), including provider-specific overrides.
type OutputPath[P any] interface {
	FileNameString() (string, bool)
	ResolveSiblingString(string) (P, error)
}

// PostfixFileWithProvider is OutputUtil.postfixFile. Nil represents a null
// Scala String; interpolation uses the literal "null" for a missing file name
// or null postfix. Provider errors propagate to the caller.
func PostfixFileWithProvider[P any](path OutputPath[P], postfix *string) (P, error) {
	name, present := path.FileNameString()
	if !present {
		name = "null"
	}
	suffix := "null"
	if postfix != nil {
		suffix = *postfix
	}
	return path.ResolveSiblingString(name + "." + suffix)
}

// OutputUnixUTF8Path is the lexical part of the OpenJDK 11 default Unix Path
// for a UTF-8 filesystem provider with identity native/Java normalization.
// It is not the Darwin normalization, Windows or custom provider runtime.
type OutputUnixUTF8Path struct{ path string }

type OutputUnixInvalidPath struct {
	Input string
	Reason string
}

func (e OutputUnixInvalidPath) Error() string { return e.Reason + ": " + e.Input }

func NewOutputUnixUTF8Path(input string) (OutputUnixUTF8Path, error) {
	if strings.IndexByte(input, 0) >= 0 {
		return OutputUnixUTF8Path{}, OutputUnixInvalidPath{input, "Nul character not allowed"}
	}
	if !utf8.ValidString(input) {
		return OutputUnixUTF8Path{}, OutputUnixInvalidPath{input, "Malformed input or input contains unmappable characters"}
	}
	var result strings.Builder
	previous := byte(0)
	end := len(input)
	for end > 0 && input[end-1] == '/' {
		end--
	}
	if end == 0 && len(input) != 0 {
		return OutputUnixUTF8Path{"/"}, nil
	}
	for i := 0; i < end; i++ {
		character := input[i]
		if character == '/' && previous == '/' {
			continue
		}
		result.WriteByte(character)
		previous = character
	}
	return OutputUnixUTF8Path{result.String()}, nil
}

func (p OutputUnixUTF8Path) String() string { return p.path }

func (p OutputUnixUTF8Path) FileNameString() (string, bool) {
	if p.path == "/" {
		return "", false
	}
	return p.path[strings.LastIndexByte(p.path, '/')+1:], true
}

func (p OutputUnixUTF8Path) ResolveSiblingString(other string) (OutputUnixUTF8Path, error) {
	child, err := NewOutputUnixUTF8Path(other)
	if err != nil {
		return OutputUnixUTF8Path{}, err
	}
	index := strings.LastIndexByte(p.path, '/')
	if index == -1 || p.path == "/" || strings.HasPrefix(child.path, "/") {
		return child, nil
	}
	parent := p.path[:index]
	if index == 0 {
		parent = "/"
	}
	if child.path == "" {
		return OutputUnixUTF8Path{parent}, nil
	}
	if parent == "/" {
		return OutputUnixUTF8Path{"/" + child.path}, nil
	}
	return OutputUnixUTF8Path{parent + "/" + child.path}, nil
}
