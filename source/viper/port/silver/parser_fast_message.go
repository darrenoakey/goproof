// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/parser/FastMessage.scala

package silver

import (
	"fmt"
	"slices"

	"gobra-direct/viper/rt"
)

// FastMessage is a message produced by FastParser, with a label, a source position and an error flag.
type FastMessage struct {
	label  string
	pos    *SourcePosition
	error_ bool
}

func NewFastMessage(label string, pos *SourcePosition, error_ bool) *FastMessage {
	return &FastMessage{label, pos, error_}
}

func (m *FastMessage) Label() string          { return m.label }
func (m *FastMessage) Pos() *SourcePosition   { return m.pos }
func (m *FastMessage) Error() bool            { return m.error_ }
func (m *FastMessage) Line() int              { return m.pos.Line() }
func (m *FastMessage) Column() int            { return m.pos.Column() }
func (*FastMessage) ProductPrefix() string    { return "FastMessage" }
func (m *FastMessage) ProductElements() []any { return []any{m.label, m.pos, m.error_} }

type FastMessageObjT struct{ _ byte }

var FastMessageObj = &FastMessageObjT{}

func (*FastMessageObjT) Apply(label string, pos Position) *FastMessage {
	switch fpos := pos.(type) {
	case *FilePosition:
		return NewFastMessage(label, SourcePositionObj.Apply(fpos.File(), fpos.Line(), fpos.Column()), true)
	default:
		panic(rt.NewMatchError(pos))
	}
}

func (*FastMessageObjT) Apply2(label string, pos Position, error_ bool) *FastMessage {
	switch fpos := pos.(type) {
	case *FilePosition:
		return NewFastMessage(label, SourcePositionObj.Apply(fpos.File(), fpos.Line(), fpos.Column()), error_)
	default:
		panic(rt.NewMatchError(pos))
	}
}

func (*FastMessageObjT) Apply3(label string, pos Position) *FastMessage {
	switch spos := pos.(type) {
	case *SourcePosition:
		return NewFastMessage(label, spos, true)
	default:
		panic(rt.NewRuntimeException("Unexpected position type."))
	}
}

// FastMessaging holds the message helpers used by FastParser. Messages are kept as a
// sequence and sorted before display.
// The Scala type alias Messages (= Seq[FastMessage]) is expanded at use sites to []*FastMessage.
type FastMessagingT struct{ _ byte }

var FastMessaging = &FastMessagingT{}

func (*FastMessagingT) NoMessages() []*FastMessage {
	return []*FastMessage{}
}

func (*FastMessagingT) AMessage(message *FastMessage) []*FastMessage {
	return []*FastMessage{message}
}

// Message makes a message list if cond is true. Stored with the position of the value.
func (*FastMessagingT) Message(value PNode, msg string, cond bool, error_ bool) []*FastMessage {
	if cond {
		var valuePos *SourcePosition
		switch p := value.ErrorPosition().(type) {
		case *SourcePosition:
			valuePos = p
		default:
			panic(rt.NewRuntimeException(fmt.Sprintf("Unexpected position type: %s (class %s)", rt.Str(p), rt.JavaClassName("viper.silver.ast", p))))
		}
		return FastMessaging.AMessage(NewFastMessage(msg, valuePos, error_))
	}
	return FastMessaging.NoMessages()
}

// Sortmessages sorts the messages by position in increasing order.
func (*FastMessagingT) Sortmessages(messages []*FastMessage) []*FastMessage {
	sorted := make([]*FastMessage, len(messages))
	copy(sorted, messages)
	lt := func(msg1, msg2 *FastMessage) bool {
		return (msg1.Line() < msg2.Line()) || ((msg1.Line() == msg2.Line()) && (msg1.Column() < msg2.Column()))
	}
	slices.SortStableFunc(sorted, func(a, b *FastMessage) int {
		if lt(a, b) {
			return -1
		}
		if lt(b, a) {
			return 1
		}
		return 0
	})
	return parser_fast_message_distinct(sorted)
}

// parser_fast_message_distinct keeps the first occurrence of each message (Scala distinct).
func parser_fast_message_distinct(xs []*FastMessage) []*FastMessage {
	out := []*FastMessage{}
	for _, m := range xs {
		dup := false
		for _, o := range out {
			if rt.Equal(m, o) {
				dup = true
				break
			}
		}
		if !dup {
			out = append(out, m)
		}
	}
	return out
}
