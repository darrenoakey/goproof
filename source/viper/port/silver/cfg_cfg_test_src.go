// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/CfgTest.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

type CfgTestT struct{ _ byte }

var CfgTest = &CfgTestT{}

func (x *CfgTestT) Main(args []string) {
	if len(args) == 0 {
		panic(rt.NewRuntimeException("No input file specified"))
	}
	path := args[0]

	file := rt.NewPath(path)
	string_ := file.ReadString()

	parsed := x.parse(string_, file).Get()
	resolver := NewResolver(parsed)
	resolved := resolver.Run(false).Get()
	translator := NewTranslator(resolved, false)
	program := translator.Translate().Get()

	for _, method := range program.Methods() {
		cfg := method.ToCfg(true, true)
		fmt.Println(method.Name())
		fmt.Println(cfg.ToDot())
	}
}

func (*CfgTestT) parse(input string, file *rt.Path) rt.Option[*PProgram] {
	program := NewFastParser().Parse(input, file, rt.None[*SilverPluginManager](), DiskLoaderObj, true)
	if rt.Forall(program.Errors(), func(e ParseReport) bool { _, ok := e.(*ParseWarning); return ok }) {
		return rt.Some(program)
	}
	return rt.None[*PProgram]()
}
