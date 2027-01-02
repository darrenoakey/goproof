// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

package core_test

import (
	"runtime"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

const patience = 10 * time.Second

func newContext(threads rt.Option[int]) *core.DefaultVerificationExecutionContext {
	return core.NewDefaultVerificationExecutionContext("Actor_System", "thread", threads)
}

func await(t *testing.T, done <-chan struct{}, what string) {
	t.Helper()
	select {
	case <-done:
	case <-time.After(patience):
		t.Fatalf("%s did not happen", what)
	}
}

// thrown returns the message of the exception that f throws.
func thrown(t *testing.T, f func()) string {
	t.Helper()
	_, err := rt.Try(func() struct{} { f(); return struct{}{} })
	if err == nil {
		t.Fatal("no exception was thrown")
	}
	return err.Error()
}

// echo replies to every message with the message itself, except for "silence".
type echo struct{}

func (echo) Receive(ctx core.ActorContext, msg any) bool {
	if msg != "silence" {
		ctx.Sender().Tell(msg)
	}
	return true
}

var echoProps = core.ActorProps{Create: func() core.Actor { return echo{} }}

func ask(t *testing.T, ref core.ActorRef, msg any, timeout time.Duration) (any, error) {
	t.Helper()
	f := ref.(core.AskActorRef).Ask(msg, timeout)
	await(t, f.Done(), "the reply")
	return f.Value()
}

func TestDefaultNumberOfThreads(t *testing.T) {
	c := newContext(rt.None[int]())
	defer c.Terminate(patience.Milliseconds())
	if want := max(3, runtime.NumCPU()); c.NThreads() != want {
		t.Errorf("NThreads() = %d, want %d", c.NThreads(), want)
	}
}

func TestThreadPoolIsBoundedAndQueuesInOrder(t *testing.T) {
	c := newContext(rt.Some(1))
	defer c.Terminate(patience.Milliseconds())
	var running atomic.Int32
	var order []int
	var tasks sync.WaitGroup
	for i := range 20 {
		tasks.Add(1)
		c.Execute(func() {
			defer tasks.Done()
			if running.Add(1) != 1 {
				t.Error("two tasks ran at once on one thread")
			}
			order = append(order, i)
			running.Add(-1)
		})
	}
	tasks.Wait()
	for i, got := range order {
		if got != i {
			t.Fatalf("tasks ran in the order %v", order)
		}
	}
}

func TestSubmit(t *testing.T) {
	c := newContext(rt.Some(2))
	defer c.Terminate(patience.Milliseconds())
	ran := false
	f := c.Submit(func() { ran = true })
	await(t, f.Done(), "the task")
	if !ran || f.Value() != nil {
		t.Errorf("ran = %t, Value() = %v", ran, f.Value())
	}
	failed := c.Submit(func() { panic(rt.NewIllegalStateException("broken")) })
	await(t, failed.Done(), "the failing task")
	if msg := thrown(t, func() { failed.Value() }); !strings.Contains(msg, "broken") {
		t.Errorf("Value() of the failed task throws %q", msg)
	}
}

func TestActors(t *testing.T) {
	c := newContext(rt.None[int]())
	defer c.Terminate(patience.Milliseconds())
	ref := c.ActorSystem().ActorOf(echoProps)
	if reply, err := ask(t, ref, 42, patience); reply != 42 || err != nil {
		t.Errorf("reply = %v, %v", reply, err)
	}
	if _, err := ask(t, ref, "silence", 20*time.Millisecond); err == nil {
		t.Error("ask succeeded without a reply")
	} else if _, ok := err.(*core.AskTimeoutException); !ok {
		t.Errorf("ask failed with %T: %v", err, err)
	}
	cause := rt.NewIllegalStateException("cause")
	if _, err := ask(t, ref, core.NewStatusFailure(cause), patience); err != error(cause) {
		t.Errorf("ask answered with Status.Failure fails with %v", err)
	}
	c.ActorSystem().ActorOfNamed(echoProps, "one")
	thrown(t, func() { c.ActorSystem().ActorOfNamed(echoProps, "one") })
}

func TestRestartReplacesOnlyTheActorSystem(t *testing.T) {
	c := newContext(rt.None[int]())
	defer c.Terminate(patience.Milliseconds())
	system, service := c.ActorSystem(), c.ExecutorService()
	restarted := c.Restart()
	await(t, restarted.Done(), "the restart")
	if restarted.Failure() != nil {
		t.Fatal(restarted.Failure())
	}
	if c.ActorSystem() == system || c.ExecutorService() != service {
		t.Error("Restart must create a new actor system and keep the executor service")
	}
	if reply, err := ask(t, c.ActorSystem().ActorOf(echoProps), "hello", patience); reply != "hello" || err != nil {
		t.Errorf("reply = %v, %v", reply, err)
	}
	thrown(t, func() { system.ActorOf(echoProps) })
}

func TestTerminate(t *testing.T) {
	c := newContext(rt.None[int]())
	ran := make(chan struct{})
	c.Execute(func() { close(ran) })
	await(t, ran, "the task")
	c.Terminate(patience.Milliseconds())
	if msg := thrown(t, func() { c.ActorSystem() }); !strings.Contains(msg, "actor system has been terminated") {
		t.Errorf("ActorSystem() throws %q", msg)
	}
	if msg := thrown(t, func() { c.Execute(func() {}) }); !strings.Contains(msg, "RejectedExecutionException") {
		t.Errorf("Execute throws %q", msg)
	}
}

// embedding is how a program extends the class, as Gobra's DefaultGobraExecutionContext does.
type embedding struct {
	*core.DefaultVerificationExecutionContext
}

var _ core.VerificationExecutionContext = embedding{}
