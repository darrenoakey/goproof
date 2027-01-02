// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: deps akka-actor (library boundary, not a Viper source file)

package core

import (
	"fmt"
	"os"
	"strings"
	"sync"
	"time"

	"gobra-direct/viper/rt"
)

type Actor interface{ Receive(ActorContext, any) bool }
type ActorRef interface{ Tell(any) }
type ActorContext interface {
	Sender() ActorRef
	Self() ActorRef
}
type ActorProps struct{ Create func() Actor }
type poisonPillT struct{ _ byte }

var PoisonPill = &poisonPillT{}

type ActorSystem interface {
	ActorOf(ActorProps) ActorRef
	ActorOfNamed(ActorProps, string) ActorRef
	Terminate() UnitFuture
}

type AskActorRef interface {
	ActorRef
	Ask(msg any, timeout time.Duration) rt.Future[any]
}

// AskTimeoutException is akka.pattern.AskTimeoutException. The native Ask implementation
// fails its future with this type if no reply arrives in time.
type AskTimeoutException struct{ rt.Exception }

func NewAskTimeoutException(msg string) *AskTimeoutException {
	return &AskTimeoutException{rt.Exception{Throwable: rt.NewThrowable("akka.pattern.AskTimeoutException", msg)}}
}

// StatusSuccess is the companion object akka.actor.Status.Success, which the
// original passes as completion message.
type StatusSuccessT struct{ _ byte }

var StatusSuccess = &StatusSuccessT{}

func (*StatusSuccessT) String() string { return "Success" }

// StatusFailure is akka.actor.Status.Failure.
type StatusFailure struct{ cause error }

func NewStatusFailure(cause error) *StatusFailure { return &StatusFailure{cause: cause} }
func (s *StatusFailure) Cause() error             { return s.cause }
func (*StatusFailure) ProductPrefix() string      { return "Failure" }
func (s *StatusFailure) ProductElements() []any   { return []any{s.cause} }

// --- Akka boundary: ActorSystem, ActorRef, ask ---

// nativeActorSystem is ActorSystem(name) with the default dispatcher; every actor is a child of the user guardian.
type nativeActorSystem struct {
	name       string
	mu         sync.Mutex
	actors     map[string]*nativeActor
	nextName   uint64
	stopping   bool
	active     sync.WaitGroup
	terminated *UnitPromise
}

func newNativeActorSystem(name string) *nativeActorSystem {
	valid := name != "" && name[0] != '-' && name[0] != '_'
	for i := 0; i < len(name); i++ {
		c := name[i]
		valid = valid && (nativeIsASCIIAlphanumeric(c) || c == '-' || c == '_')
	}
	if !valid {
		panic(rt.NewIllegalArgumentException(fmt.Sprintf(
			"invalid ActorSystem name [%s], must contain only word characters (i.e. [a-zA-Z0-9] plus non-leading '-' or '_')", name)))
	}
	return &nativeActorSystem{name: name, actors: map[string]*nativeActor{}, terminated: NewUnitPromise()}
}
func nativeIsASCIIAlphanumeric(c byte) bool {
	return 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' || '0' <= c && c <= '9'
}

// ActorOf assigns a generated name: '$' followed by a base 64 number.
func (s *nativeActorSystem) ActorOf(props ActorProps) ActorRef {
	const chars = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789+~"
	s.mu.Lock()
	defer s.mu.Unlock()
	name := "$"
	for n := s.nextName; ; {
		name += string(chars[n&63])
		if n >>= 6; n == 0 {
			break
		}
	}
	s.nextName++
	return s.start(props, name)
}
func (s *nativeActorSystem) ActorOfNamed(props ActorProps, name string) ActorRef {
	if name == "" {
		panic(newJavaThrowable("akka.actor.InvalidActorNameException", "Actor path element must not be empty "))
	}
	for i := 0; i < len(name); i++ {
		if c := name[i]; !nativeIsASCIIAlphanumeric(c) && (i == 0 && c == '$' || !strings.ContainsRune("-_.*$+:@&=,!~';", rune(c))) {
			panic(newJavaThrowable("akka.actor.InvalidActorNameException", fmt.Sprintf(
				"Invalid actor path element [%s], illegal character [%c] at position: %d. Actor paths MUST: not start with `$`, include only ASCII letters and can only contain these special characters: -_.*$+:@&=,!~';.", name, c, i)))
		}
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if _, exists := s.actors[name]; exists {
		panic(newJavaThrowable("akka.actor.InvalidActorNameException", fmt.Sprintf("actor name [%s] is not unique!", name)))
	}
	return s.start(props, name)
}

// start is called with s.mu held.
func (s *nativeActorSystem) start(props ActorProps, name string) ActorRef {
	if s.stopping {
		panic(rt.NewIllegalStateException("cannot create children while terminating or terminated"))
	}
	a := &nativeActor{system: s, name: name, props: props}
	s.actors[name] = a
	s.active.Add(1)
	return a
}
func (s *nativeActorSystem) Terminate() UnitFuture {
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.stopping {
		s.stopping = true
		for _, a := range s.actors {
			// Execute asynchronously: an actor that is not running removes itself from s.actors.
			go a.stop()
		}
		go func() {
			s.active.Wait()
			s.terminated.TryComplete(nil)
		}()
	}
	return s.terminated
}

type nativeActorMessage struct {
	message any
	sender  ActorRef
}

// nativeActor processes its mailbox in arrival order, one message at a time.
type nativeActor struct {
	system   *nativeActorSystem
	name     string
	props    ActorProps
	mu       sync.Mutex
	mailbox  []nativeActorMessage
	running  bool
	stopping bool
	stopped  bool
	instance Actor // only accessed by the goroutine that set running
}

func (a *nativeActor) String() string {
	return fmt.Sprintf("Actor[akka://%s/user/%s]", a.system.name, a.name)
}
func (a *nativeActor) Self() ActorRef { return a }

func (a *nativeActor) Tell(message any) { a.send(message, nativeDeadLetters{}) }
func (a *nativeActor) send(message any, sender ActorRef) {
	if message == nil {
		panic(newJavaThrowable("akka.actor.InvalidMessageException", "Message is null"))
	}
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.stopping {
		return // goes to the dead letters
	}
	a.mailbox = append(a.mailbox, nativeActorMessage{message, sender})
	if !a.running {
		a.running = true
		go a.run()
	}
}

// stop lets the actor finish its current message and drops the rest of the mailbox.
func (a *nativeActor) stop() {
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.stopping {
		return
	}
	a.stopping = true
	a.mailbox = nil
	if !a.running {
		a.running = true
		go a.run()
	}
}
func (a *nativeActor) run() {
	for {
		a.mu.Lock()
		if a.stopping {
			a.stopped = true
			a.mu.Unlock()
			a.system.mu.Lock()
			delete(a.system.actors, a.name)
			a.system.mu.Unlock()
			a.system.active.Done()
			return
		}
		if len(a.mailbox) == 0 {
			a.running = false
			a.mu.Unlock()
			return
		}
		next := a.mailbox[0]
		a.mailbox[0] = nativeActorMessage{}
		a.mailbox = a.mailbox[1:]
		a.mu.Unlock()

		if next.message == any(PoisonPill) {
			a.stop()
			continue
		}
		if a.instance == nil && !a.create() {
			a.stop()
			continue
		}
		if _, thrown := rt.Try(func() bool {
			return a.instance.Receive(nativeActorContext{self: a, sender: next.sender}, next.message)
		}); thrown != nil {
			// The default supervisor strategy restarts the actor on an Exception; the failing message is lost.
			rt.PrintStackTrace(os.Stderr, thrown)
			if !a.create() {
				a.stop()
			}
		}
	}
}

// create instantiates the actor; an ActorInitializationException stops it.
func (a *nativeActor) create() bool {
	instance, thrown := rt.Try(a.props.Create)
	if thrown != nil {
		rt.PrintStackTrace(os.Stderr, thrown)
		return false
	}
	a.instance = instance
	return true
}

// Ask is akka.pattern.ask.
func (a *nativeActor) Ask(message any, timeout time.Duration) rt.Future[any] {
	reply := &nativeAskReply{NewPromise[any]()}
	a.mu.Lock()
	stopped := a.stopped
	a.mu.Unlock()
	if stopped {
		reply.promise.TryComplete(nil, NewAskTimeoutException(fmt.Sprintf("Recipient [%s] had already been terminated.", a)))
		return reply.promise
	}
	if timeout <= 0 {
		return failedFuture[any](rt.NewIllegalArgumentException(fmt.Sprintf("Timeout length must be positive, question not sent to [%s].", a)))
	}
	timer := time.AfterFunc(timeout, func() {
		reply.promise.TryComplete(nil, NewAskTimeoutException(fmt.Sprintf(
			"Ask timed out on [%s] after [%d ms]. Message of type [%T]. A typical reason for `AskTimeoutException` is that the recipient actor didn't send a reply.",
			a, timeout.Milliseconds(), message)))
	})
	FutureOnComplete(OnCallingThread, rt.Future[any](reply.promise), func(any, error) { timer.Stop() })
	a.send(message, reply)
	return reply.promise
}

type nativeActorContext struct{ self, sender ActorRef }

func (c nativeActorContext) Self() ActorRef   { return c.self }
func (c nativeActorContext) Sender() ActorRef { return c.sender }

type nativeDeadLetters struct{}

func (nativeDeadLetters) Tell(any) {}

// nativeAskReply is the PromiseActorRef that is the sender of an asked message.
type nativeAskReply struct{ promise *Promise[any] }

func (r *nativeAskReply) Tell(message any) {
	if failure, ok := message.(*StatusFailure); ok {
		r.promise.TryComplete(nil, failure.Cause())
		return
	}
	r.promise.TryComplete(message, nil)
}
