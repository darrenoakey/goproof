// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/Property.scala

package silicon

import (
	"strings"

	"gobra-direct/viper/rt"
)

type Property struct {
	expression  PropertyExpression[Boolean]
	name        string
	description string
}

func NewProperty(expression PropertyExpression[Boolean], name string, description string) *Property {
 sourcePropertyNativeExpression(expression)
	rt.Require(!strings.Contains(name, " "), func() string {
		return "Property names may not contain whitespace characters."
	})
	return &Property{expression, name, description}
}

func (p *Property) Expression() PropertyExpression[Boolean] { return p.expression }
func (p *Property) Name() string                            { return p.name }
func (p *Property) Description() string                     { return p.description }

func (p *Property) ProductPrefix() string { return "Property" }
func (p *Property) ProductElements() []any {
	return []any{p.expression, p.name, p.description}
}
func (p *Property) String() string { return p.name }
