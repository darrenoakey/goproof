// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/DesugarWriter.scala.
package util

// Generics represent the Scala type parameters; S, D, I are internal.Stmt,
// internal.BlockDeclaration, and Source.Parser.Info at the AST call site.
type DesugarWriter[S, D, I any] struct {
	Info      func(S) I
	MakeSeqn  func([]S, I) S
	MakeBlock func([]D, []S, I) S
}

type Writer[S, D, R any] struct {
	stmts []S
	decls []D
	res   R
    sourceEffects *sourceWriterEffects[S,D]
}

type WriterOption[R any] struct {
	defined bool
	value   R
}

type WriterPrelude[S, R any] struct {
	Statements []S
	Result     R
}

func UnitWriter[S, D, R any](res R) Writer[S, D, R] {
	return Writer[S, D, R]{res:res}
}
func CreateWriter[S, D, R any](stmts []S, decls []D, res R) Writer[S, D, R] {
	return Writer[S, D, R]{stmts:cloneWriterVector(stmts),decls:cloneWriterVector(decls),res:res}
}
func SequenceWriter[S, D, R any](ws []Writer[S, D, R]) Writer[S, D, []R] {
	var stmts []S
	var declss []D
	results := make([]R, 0, len(ws))
	for _, w := range ws {
		s, d, r := w.Run()
		stmts = append(stmts, s...)
		declss = append(declss, d...)
		results = append(results, r)
	}
	return CreateWriter(stmts, declss, results)
}
func SomeWriterOption[R any](value R) WriterOption[R] {
	return WriterOption[R]{true, value}
}
func (w WriterOption[R]) Value() (R, bool) { return w.value, w.defined }
func OptionWriter[S, D, R any](ws WriterOption[Writer[S, D, R]]) Writer[S, D, WriterOption[R]] {
	if ws.defined {
		return MapWriter(ws.value, SomeWriterOption[R])
	}
	return UnitWriter[S, D](WriterOption[R]{})
}
func Write[S, D any](xs ...S) Writer[S, D, struct{}] {
	return Writer[S, D, struct{}]{stmts:append([]S(nil),xs...),res:struct{}{}}
}
func Declare[S, D any](xs ...D) Writer[S, D, struct{}] {
	return Writer[S, D, struct{}]{decls:append([]D(nil),xs...),res:struct{}{}}
}
func (d DesugarWriter[S, D, I]) Seqn(w Writer[S, D, S]) Writer[S, D, S] {
	if len(w.stmts) == 0 {
		return w
	}
	return CreateWriter([]S(nil), w.decls, d.MakeSeqn(appendWriterVector(w.stmts, w.res), d.Info(w.res)))
}
func (d DesugarWriter[S, D, I]) Block(w Writer[S, D, S]) S {
	if len(w.decls) == 0 && len(w.stmts) == 0 {
		return w.res
	}
	return d.MakeBlock(cloneWriterVector(w.decls), appendWriterVector(w.stmts, w.res), d.Info(w.res))
}
func (d DesugarWriter[S, D, I]) BlockV(w Writer[S, D, []S], info I) S {
	return d.MakeBlock(cloneWriterVector(w.decls), appendWriterVector(w.stmts, w.res...), info)
}
func Prelude[S, D, R any](w Writer[S, D, R]) Writer[S, D, WriterPrelude[S, R]] {
	return CreateWriter([]S(nil), w.decls, WriterPrelude[S, R]{cloneWriterVector(w.stmts), w.res})
}

// Scala Vector is immutable. Copy at the boundaries where a Go caller
// owns or receives a mutable slice; internal writers can safely share.
func cloneWriterVector[T any](values []T) []T {
	if values == nil {
		return nil
	}
	out := make([]T, len(values))
	copy(out, values)
	return out
}

func appendWriterVector[T any](left []T, right ...T) []T {
	return append(append([]T(nil), left...), right...)
}

func MapWriter[S, D, R, Q any](w Writer[S, D, R], fun func(R) Q) Writer[S, D, Q] {
	return Writer[S, D, Q]{stmts:w.stmts,decls:w.decls,res:fun(w.res),sourceEffects:sourceWriterEffectMap(w.sourceEffects)}
}
func StarWriter[S, D, R, Q any](w Writer[S, D, R], fun Writer[S, D, func(R) Q]) Writer[S, D, Q] {
	if e:=sourceWriterEffectCombine(w.sourceEffects,fun.sourceEffects);e!=nil{
        return Writer[S,D,Q]{stmts:e.stmts.Values(),decls:e.decls.Values(),res:fun.res(w.res),sourceEffects:e}
    }
    return Writer[S,D,Q]{stmts:appendWriterVector(w.stmts,fun.stmts...),decls:appendWriterVector(w.decls,fun.decls...),res:fun.res(w.res)}
}
func FlatMapWriter[S, D, R, Q any](writer Writer[S, D, R], fun func(R) Writer[S, D, Q]) Writer[S, D, Q] {
	w := fun(writer.res)
	if e:=sourceWriterEffectCombine(writer.sourceEffects,w.sourceEffects);e!=nil{
        return Writer[S,D,Q]{stmts:e.stmts.Values(),decls:e.decls.Values(),res:w.res,sourceEffects:e}
    }
    return Writer[S,D,Q]{stmts:appendWriterVector(writer.stmts,w.stmts...),decls:appendWriterVector(writer.decls,w.decls...),res:w.res}
}
func (w Writer[S, D, R]) WithFilter(fun func(R) bool) Writer[S, D, R] {
	if !fun(w.res) {
		panic("assertion failed")
	}
	return w
}
func (w Writer[S, D, R]) Run() ([]S, []D, R) { return cloneWriterVector(w.stmts), cloneWriterVector(w.decls), w.res }
func (w Writer[S, D, R]) Written() []S       { return cloneWriterVector(w.stmts) }
func (w Writer[S, D, R]) Declared() []D      { return cloneWriterVector(w.decls) }
