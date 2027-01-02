/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2009-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 util/Environments.scala and util/Counter.scala, plus the Entity
// base class from util/Entity.scala.
//
// Scala environments are immutable persistent structures: a scope map is never changed
// after construction, so two environments that share a tail share it safely. The Go
// port keeps that discipline with copy-on-write: Enter, Define, DefineIfNew and Rootenv
// always allocate a fresh head scope and a fresh list, and never mutate a scope that is
// already part of an environment. Scope maps returned by these functions must therefore
// be treated as read-only by callers.
package sourcebase

import (
	"fmt"
	"sort"
	"strings"
	"sync"
)

// Counter is Kiama's Counter: a synchronized integer starting at init (default -1 in
// Scala; pass the initial value explicitly).
type Counter struct {
	mu    sync.Mutex
	init  int
	value int
}

func NewCounter(init int) *Counter { return &Counter{init: init, value: init} }

// Value returns the current value without advancing.
func (c *Counter) Value() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.value
}

// Next advances by inc and returns the new value. Kiama's default inc is 1.
func (c *Counter) Next(inc int) int {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.value += inc
	return c.value
}

// Reset sets the counter back to to, or to its initial value when to is nil.
func (c *Counter) Reset(to *int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if to == nil {
		c.value = c.init
	} else {
		c.value = *to
	}
}

// Entity mirrors Kiama's abstract class Entity.
type Entity interface {
	// IsError reports whether this entity represents an error state. Default: no.
	IsError() bool
}

// Environments is Kiama's trait Environments[E <: Entity], generic over the entity type.
// Environment is a stack of scopes, innermost first (Scala's List[Scope] with the head
// being the innermost scope).
type Environments[E Entity] struct {
	// NameCounter counts generated names; one per Environments instance, as in Scala.
	nameCounter *Counter
}

// NewEnvironments creates the environment library with a fresh name counter at 0.
func NewEnvironments[E Entity]() *Environments[E] {
	return &Environments[E]{nameCounter: NewCounter(0)}
}

// Named is Kiama's trait Named inside Environments: a name with a unique number.
type Named struct {
	// Ident is the underlying name of this thing.
	Ident string
	num   int
}

// NewNamed assigns the next unique number from the counter, as the Scala val does at
// construction time.
func (e *Environments[E]) NewNamed(ident string) Named {
	return Named{Ident: ident, num: e.nameCounter.Next(1)}
}

// Num is the unique number of this named thing.
func (n Named) Num() int { return n.num }

// Id is a unique identifier for this thing, incorporating the underlying name.
func (n Named) Id() string { return fmt.Sprintf("%s%d", n.Ident, n.num) }

// String mirrors `override def toString: String = ident`.
func (n Named) String() string { return n.Ident }

// Scope is Kiama's type Scope = Map[String, E].
type Scope[E Entity] map[string]E

// Environment is Kiama's type Environment = List[Scope]. Index 0 is the innermost scope.
type Environment[E Entity] []Scope[E]

// Rootenv creates an environment with a single scope containing the given bindings.
// Later bindings for the same name overwrite earlier ones, as HashMap(bindings: _*) does.
func (e *Environments[E]) Rootenv(bindings ...struct {
	Name   string
	Entity E
}) Environment[E] {
	scope := make(Scope[E], len(bindings))
	for _, b := range bindings {
		scope[b.Name] = b.Entity
	}
	return Environment[E]{scope}
}

// copyScope returns a fresh map with the same bindings; the result is owned by the caller.
func copyScope[E Entity](s Scope[E]) Scope[E] {
	out := make(Scope[E], len(s)+1)
	for k, v := range s {
		out[k] = v
	}
	return out
}

// Enter pushes a new empty scope onto env. The tail is shared, which is safe because
// scopes are never mutated in place by this library.
func (e *Environments[E]) Enter(env Environment[E]) Environment[E] {
	out := make(Environment[E], 0, len(env)+1)
	out = append(out, make(Scope[E]))
	out = append(out, env...)
	return out
}

// Leave pops the innermost scope. Kiama calls sys.error on an empty environment.
func (e *Environments[E]) Leave(env Environment[E]) Environment[E] {
	if len(env) == 0 {
		panic("leave called on empty environment")
	}
	return env[1:]
}

// Define binds i to e in the innermost scope and returns the resulting environment.
// The head scope is copied so that other environments sharing it are unaffected.
func (e *Environments[E]) Define(env Environment[E], i string, entity E) Environment[E] {
	if len(env) == 0 {
		panic("define called on empty environment")
	}
	head := copyScope(env[0])
	head[i] = entity
	out := make(Environment[E], 0, len(env))
	out = append(out, head)
	out = append(out, env[1:]...)
	return out
}

// DefineIfNew binds i to enew unless i is already defined in the innermost scope, in
// which case it binds i to eold. eold and enew are by-name in Scala and are passed as
// functions so that only the selected one is evaluated.
func (e *Environments[E]) DefineIfNew(env Environment[E], i string, eold func() E, enew func() E) Environment[E] {
	if e.isDefinedInScope(env, i) {
		return e.Define(env, i, eold())
	}
	return e.Define(env, i, enew())
}

func (e *Environments[E]) isDefinedInScope(env Environment[E], i string) bool {
	if len(env) == 0 {
		return false
	}
	_, ok := env[0][i]
	return ok
}

// IsDefinedInScope reports whether i is bound in the innermost scope of env.
func (e *Environments[E]) IsDefinedInScope(env Environment[E], i string) bool {
	return e.isDefinedInScope(env, i)
}

// IsDefinedInScope reports whether the scope itself contains i (Kiama's overload).
func IsDefinedInScope[E Entity](scope Scope[E], i string) bool {
	_, ok := scope[i]
	return ok
}

// IsDefinedInEnv reports whether i is bound in any scope of env.
func (e *Environments[E]) IsDefinedInEnv(env Environment[E], i string) bool {
	for _, s := range env {
		if IsDefinedInScope(s, i) {
			return true
		}
	}
	return false
}

// IsDefinedInInner reports whether i is bound in the innermost scope. It is the same
// predicate as IsDefinedInScope(env, i); Kiama defines both.
func (e *Environments[E]) IsDefinedInInner(env Environment[E], i string) bool {
	return e.isDefinedInScope(env, i)
}

// IsDefinedInOuter reports whether i is bound in any scope other than the innermost.
func (e *Environments[E]) IsDefinedInOuter(env Environment[E], i string) bool {
	if len(env) == 0 {
		return false
	}
	return e.IsDefinedInEnv(env[1:], i)
}

// Lookup mirrors `lookup(env, i, e, local = false)`: with local, the innermost scope's
// binding or e; otherwise the innermost scope defining i, or e when none does. e is
// by-name in Scala and is passed as a function so it is only evaluated when needed.
func (e *Environments[E]) Lookup(env Environment[E], i string, fallback func() E, local bool) E {
	if len(env) == 0 {
		return fallback()
	}
	if local {
		if v, ok := env[0][i]; ok {
			return v
		}
		return fallback()
	}
	if e.isDefinedInScope(env, i) {
		return env[0][i]
	}
	return e.Lookup(env[1:], i, fallback, false)
}

// Format mirrors `format(env)` of org/bitbucket/inkytonik/kiama/util/Environments.scala. The
// document there contains no group, so every `line` is a line break and the layout does not
// depend on the width: a scope is `"scope" <> nest(line <> vsep(entries))`, which leaves an
// indented empty line for an empty scope. Kiama's default indentation is 4. Entries are in
// name order, since Scala's order is that of the hash map.
func (e *Environments[E]) Format(env Environment[E]) string {
	if len(env) == 0 {
		return "no scopes"
	}
	const nestedLine = "\n    "
	var b strings.Builder
	for si, s := range env {
		if si > 0 {
			b.WriteString("\n")
		}
		b.WriteString("scope")
		keys := make([]string, 0, len(s))
		for k := range s {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		b.WriteString(nestedLine)
		for i, k := range keys {
			if i > 0 {
				b.WriteString(nestedLine)
			}
			b.WriteString("\"" + k + "\" -> " + formatValue(s[k], nestedLine))
		}
	}
	return b.String()
}

// formatValue is PrettyPrinter.value (output/PrettyPrinter.scala): "null", or the lines of
// v.toString, separated by line breaks at the current indentation.
func formatValue(v any, line string) string {
	if v == nil {
		return "null"
	}
	text := strings.ReplaceAll(fmt.Sprint(v), "\r\n", "\n")
	return strings.ReplaceAll(strings.TrimSuffix(text, "\n"), "\n", line)
}
