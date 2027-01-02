/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2013-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 util/Positions.scala and util/Source.scala.
package sourcebase

import (
	"fmt"
	"strings"
	"sync"
	"unicode/utf16"
)

type ContentSource interface {
	Name() string
	SourceContent() string
}

type Position struct {
	Line, Column int
	Source       ContentSource
}

func (p Position) Format() string {
	name := p.Source.Name()
	if name != "" {
		name += ":"
	}
	return fmt.Sprintf("%s%d:%d:", name, p.Line, p.Column)
}

func sourceChars(src ContentSource) []uint16 { return utf16.Encode([]rune(src.SourceContent())) }

func lineStarts(chars []uint16) []int {
	starts := []int{0}
	for i, ch := range chars {
		if ch == '\n' {
			starts = append(starts, i+1)
		}
	}
	return starts
}

func lineFinish(chars []uint16, starts []int, line int) int {
	if line == len(starts) {
		return len(chars)
	}
	return starts[line] - 1
}

func OptLineContents(src ContentSource, line int) (string, bool) {
	chars := sourceChars(src)
	starts := lineStarts(chars)
	if line >= 1 && line <= len(starts) {
		return string(utf16.Decode(chars[starts[line-1]:lineFinish(chars, starts, line)])), true
	}
	if line == len(starts)+1 {
		return "", true
	}
	return "", false
}
func (p Position) OptContext() (string, bool) {
	line, ok := OptLineContents(p.Source, p.Line)
	if !ok {
		return "", false
	}
	return line + "\n" + strings.Repeat(" ", max(0, p.Column-1)) + "^", true
}
func (p Position) OptOffset() (int, bool) {
	chars := sourceChars(p.Source)
	starts := lineStarts(chars)
	if p.Line >= 1 && p.Line <= len(starts) {
		start := starts[p.Line-1]
		if p.Column >= 1 && p.Column <= lineFinish(chars, starts, p.Line)-start+1 {
			return start + p.Column - 1, true
		}
	}
	return 0, false
}
func OffsetToPosition(src ContentSource, offset int) Position {
	starts := lineStarts(sourceChars(src))
	for i := len(starts) - 1; i >= 0; i-- {
		if offset >= starts[i] {
			return Position{i + 1, offset - starts[i] + 1, src}
		}
	}
	return Position{0, 0, src}
}
func (p Position) Op2(op func(int, int) bool, other Position) bool {
	l, lOK := p.OptOffset()
	r, rOK := other.OptOffset()
	return lOK && rOK && op(l, r)
}
func (p Position) LessEqual(other Position) bool {
	return p.Op2(func(l, r int) bool { return l <= r }, other)
}
func (p Position) Less(other Position) bool {
	return p.Op2(func(l, r int) bool { return l < r }, other)
}
func (p Position) Between(start, finish Position) bool { return start.LessEqual(p) && p.Less(finish) }

// SourceOptionPositionKey marks a source Option view, not its identity.
// The frontend domain adapter extracts the retained actual Option cell.
type SourceOptionPositionKey interface { SourceOptionPositionKey() }
type SourceOptionPositionDomain interface {
	Get(SourceOptionPositionKey, bool) (Position, bool)
	Put(SourceOptionPositionKey, Position, bool, bool)
	Remove(SourceOptionPositionKey, bool)
	Reset(bool)
}
type sourceOptionPositionDomainUnavailable struct{}
func (*sourceOptionPositionDomainUnavailable) Error() string { return "unresolved source Option position owner" }

// SourceBodyPairPositionKey denotes only the concrete retained frontend
// body Tuple2; its actual pointer identity is checked by the domain.
type SourceBodyPairPositionKey interface { SourceBodyPairPositionKey() }
type SourceBodyPairPositionDomain interface {
    Get(SourceBodyPairPositionKey, bool) (Position, bool)
    Put(SourceBodyPairPositionKey, Position, bool, bool)
    Remove(SourceBodyPairPositionKey, bool)
    Reset(bool)
}
type sourceBodyPairPositionDomainUnavailable struct{}
func (*sourceBodyPairPositionDomainUnavailable) Error() string { return "unresolved source body pair position owner" }

// SourceAstVectorPositionKey denotes the admitted retained Vector
// view, not a separately keyed native slice.
type SourceAstVectorPositionKey interface { SourceAstVectorPositionKey() }
type SourceAstVectorPositionDomain interface {
    Get(SourceAstVectorPositionKey, bool) (Position, bool)
    Put(SourceAstVectorPositionKey, Position, bool, bool)
    Remove(SourceAstVectorPositionKey, bool)
    Reset(bool)
}
type sourceAstVectorPositionDomainUnavailable struct{}
func (*sourceAstVectorPositionDomainUnavailable) Error() string { return "unresolved admitted source Vector position owner" }

type Positions struct {
	// Existing ordinary keys remain unchanged. Source Option keys use only
	// their actual weak identity domain, never these legacy strong maps.
	// The distinct body-pair and admitted source Vector domains have the same rule.
	startMap, finishMap sync.Map
	optionDomain SourceOptionPositionDomain
	bodyPairDomain SourceBodyPairPositionDomain
	vectorDomain SourceAstVectorPositionDomain
}

func NewPositionsWithSourceOptionDomain(domain SourceOptionPositionDomain) *Positions {
	if domain==nil { panic(&sourceOptionPositionDomainUnavailable{}) }
	return &Positions{optionDomain:domain}
}

func NewPositionsWithSourceOptionAndBodyPairDomains(optionDomain SourceOptionPositionDomain, bodyPairDomain SourceBodyPairPositionDomain) *Positions {
    if bodyPairDomain==nil { panic(&sourceBodyPairPositionDomainUnavailable{}) }
    ps:=NewPositionsWithSourceOptionDomain(optionDomain)
    ps.bodyPairDomain=bodyPairDomain
    return ps
}
func NewPositionsWithSourceOptionBodyPairAndVectorDomains(optionDomain SourceOptionPositionDomain, bodyPairDomain SourceBodyPairPositionDomain, vectorDomain SourceAstVectorPositionDomain) *Positions {
    if vectorDomain==nil { panic(&sourceAstVectorPositionDomainUnavailable{}) }
    ps:=NewPositionsWithSourceOptionAndBodyPairDomains(optionDomain,bodyPairDomain)
    ps.vectorDomain=vectorDomain
    return ps
}
func (ps *Positions) vectorKey(t any) (SourceAstVectorPositionKey,bool) {
    key,ok:=t.(SourceAstVectorPositionKey)
    if ok && ps.vectorDomain==nil { panic(&sourceAstVectorPositionDomainUnavailable{}) }
    return key,ok
}
func (ps *Positions) bodyPairKey(t any) (SourceBodyPairPositionKey,bool) {
    key,ok:=t.(SourceBodyPairPositionKey)
    if ok && ps.bodyPairDomain==nil { panic(&sourceBodyPairPositionDomainUnavailable{}) }
    return key,ok
}
func (ps *Positions) optionKey(t any) (SourceOptionPositionKey,bool) {
	key,ok:=t.(SourceOptionPositionKey)
	if ok && ps.optionDomain==nil { panic(&sourceOptionPositionDomainUnavailable{}) }
	return key,ok
}
func (ps *Positions) ordinaryPositionMap(finish bool) *sync.Map {
	if finish { return &ps.finishMap }
	return &ps.startMap
}
func (ps *Positions) position(t any, finish bool) (Position,bool) {
	if key,ok:=ps.optionKey(t);ok { return ps.optionDomain.Get(key,finish) }
	if key,ok:=ps.bodyPairKey(t);ok { return ps.bodyPairDomain.Get(key,finish) }
	if key,ok:=ps.vectorKey(t);ok { return ps.vectorDomain.Get(key,finish) }
	v,ok:=ps.ordinaryPositionMap(finish).Load(t)
	if !ok { return Position{},false }
	return v.(Position),true
}
func (ps *Positions) putPosition(t any,p Position,finish,onlyAbsent bool) {
	if key,ok:=ps.optionKey(t);ok { ps.optionDomain.Put(key,p,finish,onlyAbsent); return }
	if key,ok:=ps.bodyPairKey(t);ok { ps.bodyPairDomain.Put(key,p,finish,onlyAbsent); return }
	if key,ok:=ps.vectorKey(t);ok { ps.vectorDomain.Put(key,p,finish,onlyAbsent); return }
	m:=ps.ordinaryPositionMap(finish)
	if onlyAbsent { m.LoadOrStore(t,p) } else { m.Store(t,p) }
}
func (ps *Positions) removePosition(t any,finish bool) {
	if key,ok:=ps.optionKey(t);ok { ps.optionDomain.Remove(key,finish); return }
	if key,ok:=ps.bodyPairKey(t);ok { ps.bodyPairDomain.Remove(key,finish); return }
	if key,ok:=ps.vectorKey(t);ok { ps.vectorDomain.Remove(key,finish); return }
	ps.ordinaryPositionMap(finish).Delete(t)
}
func (ps *Positions) GetStart(t any) (Position,bool) { return ps.position(t,false) }
func (ps *Positions) GetFinish(t any) (Position,bool) { return ps.position(t,true) }
func (ps *Positions) SetStart(t any,p Position) { ps.putPosition(t,p,false,true) }
func (ps *Positions) SetFinish(t any,p Position) { ps.putPosition(t,p,true,true) }
func (ps *Positions) SetAllPositions(t any, p Position) { ps.SetStart(t, p); ps.SetFinish(t, p) }
func DupPos[T any](ps *Positions, a any, t T) T { return DupRangePos(ps, a, a, t) }
func DupRangePos[T any](ps *Positions, a, b any, t T) T {
	if p,ok:=ps.GetStart(a);ok { ps.putPosition(t,p,false,false) }
	if p,ok:=ps.GetFinish(b);ok { ps.putPosition(t,p,true,false) }
	return t
}
func (ps *Positions) Reset() {
	ps.startMap.Clear()
	if ps.optionDomain!=nil { ps.optionDomain.Reset(false) }
	if ps.bodyPairDomain!=nil { ps.bodyPairDomain.Reset(false) }
	if ps.vectorDomain!=nil { ps.vectorDomain.Reset(false) }
	ps.finishMap.Clear()
	if ps.optionDomain!=nil { ps.optionDomain.Reset(true) }
	if ps.bodyPairDomain!=nil { ps.bodyPairDomain.Reset(true) }
	if ps.vectorDomain!=nil { ps.vectorDomain.Reset(true) }
}
func (ps *Positions) ResetAllAt(ts []any) {
	for _,t:=range ts { ps.removePosition(t,false) }
	for _,t:=range ts { ps.removePosition(t,true) }
}
func (ps *Positions) ResetAt(t []any) { ps.startMap.Delete(t); ps.finishMap.Delete(t) }
func (ps *Positions) Substring(s, f Position) (string, bool) {
	// Kiama matches the strict tuple (s.optOffset, f.optOffset).
	start, startOK := s.OptOffset()
	finish, finishOK := f.OptOffset()
	if !startOK || !finishOK {
		return "", false
	}
	return string(utf16.Decode(sourceChars(s.Source)[start:finish])), true
}
func (ps *Positions) TextOf(t any) (string, bool) {
	s, sOK := ps.GetStart(t)
	f, fOK := ps.GetFinish(t)
	if sOK && fOK {
		return ps.Substring(s, f)
	}
	return "", false
}
func FindNodesContaining[T any](ps *Positions, nodes []T, p Position) []T {
	var out []T
	for _, t := range nodes {
		s, sOK := ps.GetStart(t)
		f, fOK := ps.GetFinish(t)
		if sOK && fOK && p.Between(s, f) {
			out = append(out, t)
		}
	}
	return out
}
func (ps *Positions) Indent(text string, t any) string {
	if start, ok := ps.GetStart(t); ok {
		return strings.ReplaceAll(text, "\n", "\n"+strings.Repeat(" ", max(0, start.Column-1)))
	}
	return text
}
