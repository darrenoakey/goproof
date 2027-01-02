// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala788–843 inverse retained table closure.
package silver
import "gobra-direct/viper/deps/scalachamp"
func sourceChopperInverse(p *Program)(sourceChopperInverseProgram,bool){
 // Exact constructor: independent six actual tables before closure.
 tables,k:=sourceChopperNewInverseTables(p);if !k{return nil,false}
 return func(vertices scalachamp.Set[Vertex])(*Program,bool){
    if !vertices.Valid(){return nil,false}
    methods,k:=sourceChopperInverseMethods(tables,vertices);if !k{return nil,false}
    functions,k:=sourceChopperInverseFunctions(tables,vertices);if !k{return nil,false}
    preds,k:=sourceChopperInversePredicates(tables,vertices);if !k{return nil,false}
    fields,k:=sourceChopperInverseFields(tables,vertices);if !k{return nil,false}
    domains,k:=sourceChopperInverseDomains(tables,vertices);if !k{return nil,false}
    // Original program.copy only replaces these five first-list
    // fields. Actual retained extensions default then second-list.
    f,k:=ScopedSourceProgramFieldsOf(p);if !k{return nil,false}
    return NewScopedSourceProgram(ScopedSourceProgramFields{Methods:methods,Functions:functions,Predicates:preds,Fields:fields,Domains:domains,Extensions:f.Extensions},p.Pos(),p.Info(),p.ErrT())
 },true
}
