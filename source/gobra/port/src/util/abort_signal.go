// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/AbortSignal.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

import (
	"fmt"
	"os"
	"runtime/debug"
	"sync"
	"sync/atomic"
)

// AbortSignal cooperatively aborts verification. The mutex only protects
// add/poll operations analogous to ConcurrentLinkedQueue; draining never
// holds the lock through listener execution.
type AbortSignal struct {
	aborted   atomic.Bool
	mu        sync.Mutex
	listeners []func()
}

func (s *AbortSignal) IsAborted() bool { return s.aborted.Load() }

func (s *AbortSignal) Abort() {
	s.aborted.Store(true)
	s.notifyAndDeregisterListeners()
}

func (s *AbortSignal) OnAbort(listener func()) {
	if listener == nil {
		panic("null abort listener")
	}
	s.mu.Lock()
	s.listeners = append(s.listeners, listener)
	s.mu.Unlock()
	if s.IsAborted() {
		s.notifyAndDeregisterListeners()
	}
}

func (s *AbortSignal) poll() func() {
	s.mu.Lock()
	defer s.mu.Unlock()
	if len(s.listeners) == 0 {
		return nil
	}
	listener := s.listeners[0]
	s.listeners[0] = nil
	s.listeners = s.listeners[1:]
	return listener
}

func (s *AbortSignal) notifyAndDeregisterListeners() {
	for listener := s.poll(); listener != nil; listener = s.poll() {
		invokeAbortListener(listener)
	}
}

func invokeAbortListener(listener func()) {
	defer func() {
		if e := recover(); e != nil {
			fmt.Fprintf(os.Stderr, "%v\n%s", e, debug.Stack())
		}
	}()
	listener()
}

type AbortedException struct{}

func (AbortedException) Error() string { return "the verification has been aborted" }
