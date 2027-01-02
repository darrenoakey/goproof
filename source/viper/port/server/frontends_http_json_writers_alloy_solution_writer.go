// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/http/jsonWriters/AlloySolutionWriter.scala

package server

import "strings"

type AlloySolutionWriterT struct{ _ byte }
var AlloySolutionWriter=&AlloySolutionWriterT{}

// Alloy data interfaces at the unchanged writer boundary.
type A4Tuple interface {
	Arity() int
	Atom(i int) string
}
type AlloyField interface {Label() string}
type AlloySig interface {
	Label() string
	GetFields() []AlloyField
}
type AlloyExprVar interface {
	Label() string
	Type() interface{String() string}
}
type A4Solution interface {
	GetAllReachableSigs() []AlloySig
	GetAllAtoms() []AlloyExprVar
	EvalField(AlloyField) []A4Tuple
	EvalSig(AlloySig) []A4Tuple
}

func (*AlloySolutionWriterT) toJSON(t A4Tuple) []string {
	atoms:=make([]string,0,t.Arity())
	for i:=0;i<t.Arity();i++ {atoms=append(atoms,t.Atom(i))}
	return atoms
}
func (w *AlloySolutionWriterT) toJSON2(f AlloyField,sol A4Solution) map[string]any {
	tuples:=sol.EvalField(f)
	atoms:=make([][]string,len(tuples))
	for i,t:=range tuples{atoms[i]=w.toJSON(t)}
	return map[string]any{"name":f.Label(),"atoms":atoms}
}
func (w *AlloySolutionWriterT) toJSON3(sig AlloySig,sol A4Solution) map[string]any {
	atoms:=make([]string,0)
	for _,t:=range sol.EvalSig(sig){atoms=append(atoms,w.toJSON(t)...)}
	declared:=sig.GetFields()
	fields:=make([]map[string]any,len(declared))
	for i,f:=range declared{fields[i]=w.toJSON2(f,sol)}
	return map[string]any{"label":sig.Label(),"atoms":atoms,"fields":fields}
}
func (*AlloySolutionWriterT) toJSON4(atom AlloyExprVar) map[string]any {
	return map[string]any{"name":atom.Label(),"type":atom.Type().String()}
}
func (w *AlloySolutionWriterT) ToJSON(solution A4Solution) map[string]any {
	signatures:=make([]map[string]any,0)
	for _,sig:=range solution.GetAllReachableSigs(){
		if strings.HasPrefix(sig.Label(),"this/"){signatures=append(signatures,w.toJSON3(sig,solution))}
	}
	allAtoms:=solution.GetAllAtoms()
	atoms:=make([]map[string]any,len(allAtoms))
	for i,atom:=range allAtoms{atoms[i]=w.toJSON4(atom)}
	return map[string]any{"signatures":signatures,"atoms":atoms}
}
