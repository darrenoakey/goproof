// Package smtlib runs an explicitly restricted SMT-LIB QF_IDL stream in Go.
// It is not a drop-in Z3 adapter. In particular it refuses the unimplemented
// sorts, options, commands, terms and axioms of the full Silicon preamble.
package smtlib

import (
	"bufio"
	"context"
	"errors"
	"fmt"
	"io"
	"strconv"
	"strings"
	"time"

	"github.com/darrenoakey/goproof/solver"
	"github.com/darrenoakey/goproof/solver/idl"
)

const generatedPrefix = "~goproof!"

type state struct {
	globals                         map[string]bool
	globalDecls                     bool
	session                         idl.Session
	out                             io.Writer
	types                           map[string]sort
	names                           []string
	marks                           []int
	logic, models, acknowledgements bool
	nextSymbol                      int
	limit                           time.Duration
	checked                         bool
	result                          idl.Result
	why                             string
}

// Run interprets one SMT-LIB text stream until EOF or exit. It writes each
// response immediately to dst. A caller using a blocking reader/writer must
// arrange its own I/O interruption. Syntax, protocol and unsupported feature
// errors stop the stream and return an error; checks that exceed their limits
// produce "unknown". Always handle Run's error; earlier responses are not a
// verdict about a later command. Models apply only to the most recent check.
func Run(ctx context.Context, src io.Reader, dst io.Writer) error {
	s := state{out: dst, types: map[string]sort{}, globals: map[string]bool{}}
	p := parser{buf: bufio.NewReader(src)}
	for {
		b, err := p.lead(ctx)
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		cmd, err := p.read(ctx, b, 0)
		if err != nil {
			return err
		}
		if len(cmd.list) == 1 && cmd.list[0].atom == "exit" {
			return nil
		}
		if err := s.command(ctx, cmd.list); err != nil {
			return fmt.Errorf("SMT command at byte %d: %w", p.bytes, err)
		}
	}
}

func (s *state) emit(line string) error {
	_, err := fmt.Fprintln(s.out, line)
	return err
}

func (s *state) command(ctx context.Context, parts []expression) error {
	if len(parts) == 0 || parts[0].atom == "" {
		return fmt.Errorf("expected SMT command")
	}
	cmd, args := parts[0].atom, parts[1:]
	switch cmd {
	case "get-info":
		if len(args) == 1 {
			return s.info(args[0].atom)
		}
	case "get-model":
		if len(args) == 0 && s.models && s.checked && s.result.Status == solver.SAT {
			return s.model()
		}
	case "check-sat":
		if len(args) == 0 && s.logic {
			return s.check(ctx)
		}
	case "set-logic":
		if len(args) == 1 && args[0].atom == "QF_IDL" && !s.logic {
			s.logic = true
			return s.ack()
		}
	case "set-option":
		if len(args) == 2 {
			if err := s.option(args[0].atom, args[1].atom); err != nil {
				return err
			}
			return s.ack()
		}
	case "declare-const", "declare-fun", "assert", "push", "pop":
		if !s.logic {
			return fmt.Errorf("set-logic QF_IDL is required before %s", cmd)
		}
		if err := s.update(cmd, args); err != nil {
			return err
		}
		s.checked = false
		return s.ack()
	default:
		return fmt.Errorf("unsupported SMT command %q", cmd)
	}
	return fmt.Errorf("unsupported arguments or state for %q", cmd)
}

func (s *state) update(cmd string, args []expression) error {
	switch cmd {
	case "declare-const":
		if len(args) == 2 {
			return s.declare(args[0].atom, sort(args[1].atom))
		}
	case "declare-fun":
		if len(args) == 3 && args[1].list != nil && len(args[1].list) == 0 {
			return s.declare(args[0].atom, sort(args[2].atom))
		}
	case "assert":
		if len(args) == 1 {
			a, err := s.logical(args[0])
			if err != nil {
				return err
			}
			return s.session.Assert(a)
		}
	case "push":
		if len(args) == 1 && args[0].atom == "1" {
			if err := s.session.Push(); err != nil {
				return err
			}
			s.marks = append(s.marks, len(s.names))
			return nil
		}
	case "pop":
		if len(args) == 1 && args[0].atom == "1" {
			if err := s.session.Pop(); err != nil {
				return err
			}
			n := len(s.marks) - 1
			m := s.marks[n]
			keep := m
			for _, name := range s.names[m:] {
				if s.globals[name] {
					s.names[keep] = name
					keep++
				} else {
					delete(s.types, name)
					delete(s.globals, name)
				}
			}
			clear(s.names[keep:])
			s.names, s.marks = s.names[:keep], s.marks[:n]
			return nil
		}
	}
	return fmt.Errorf("unsupported SMT command form %q", cmd)
}

func (s *state) ack() error {
	if s.acknowledgements {
		return s.emit("success")
	}
	return nil
}

func (s *state) info(key string) error {
	switch key {
	case ":name":
		return s.emit(`(:name "GoProof IDL")`)
	case ":version":
		return s.emit(`(:version "idl-preview-1")`)
	case ":reason-unknown":
		if s.checked && s.result.Status == solver.Unknown {
			return s.emit("(:reason-unknown " + strconv.Quote(s.why) + ")")
		}
	}
	return fmt.Errorf("unsupported SMT information request %q", key)
}

func (s *state) option(key, value string) error {
	switch key {
	case ":print-success", ":produce-models", ":global-decls":
		if value == "true" || value == "false" {
			switch key {
			case ":print-success":
				s.acknowledgements = value == "true"
			case ":produce-models":
				s.models = value == "true"
			case ":global-decls":
				s.globalDecls = value == "true"
			}
			return nil
		}
	case ":timeout":
		n, ok := numeral(value)
		if ok && n.IsInt64() && n.Int64() <= 60_000 {
			s.limit = time.Duration(n.Int64()) * time.Millisecond
			return nil
		}
	}
	return fmt.Errorf("unsupported SMT option or value %q", key)
}

func (s *state) fresh() (idl.Literal, error) {
	s.nextSymbol++
	name := generatedPrefix + strconv.Itoa(s.nextSymbol)
	return idl.Bool(name), s.session.DeclareBool(name)
}

func (s *state) declare(name string, typ sort) error {
	if !simpleSymbol(name) || strings.HasPrefix(name, generatedPrefix) {
		return fmt.Errorf("unsupported SMT symbol %q", name)
	}
	var err error
	switch typ {
	case sortInt:
		if s.globalDecls {
			err = s.session.DeclareGlobalInt(name)
		} else {
			err = s.session.DeclareInt(name)
		}
	case sortBool:
		if s.globalDecls {
			err = s.session.DeclareGlobalBool(name)
		} else {
			err = s.session.DeclareBool(name)
		}
	default:
		return fmt.Errorf("unsupported SMT sort %q", typ)
	}
	if err != nil {
		return err
	}
	s.names = append(s.names, name)
	s.types[name] = typ
	s.globals[name] = s.globalDecls
	return nil
}

func simpleSymbol(name string) bool {
	switch name {
	case "", "true", "false", "let", "forall", "exists", "match", "par", "as", "_", "Int", "Bool", "Real", "String", "Array", "and", "or", "not", "distinct", "ite", "xor", "div", "mod", "abs", "to_int", "to_real", "is_int":
		return false
	}
	for i, c := range name {
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || (i > 0 && (c == '.' || (c >= '0' && c <= '9'))) {
			continue
		}
		return false
	}
	return true
}

func (s *state) check(ctx context.Context) error {
	if s.limit != 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, s.limit)
		defer cancel()
	}
	r, err := s.session.Check(ctx)
	s.checked, s.result = true, r
	if err != nil {
		s.why = "incomplete"
		if errors.Is(err, context.DeadlineExceeded) {
			s.why = "timeout"
		} else if errors.Is(err, solver.ErrLimit) {
			s.why = "resource limit"
		} else if errors.Is(err, context.Canceled) {
			s.why = "canceled"
		}
		return s.emit("unknown")
	}
	return s.emit(strings.ToLower(r.Status.String()))
}

func (s *state) model() error {
	var text strings.Builder
	text.WriteByte('(')
	for _, name := range s.names {
		typ := s.types[name]
		var val string
		if typ == sortInt {
			v, found := s.result.Model.Int(name)
			if !found {
				return fmt.Errorf("model is missing %q", name)
			}
			val = v.String()
			if v.Sign() < 0 {
				val = "(- " + val[1:] + ")"
			}
		} else {
			v, found := s.result.Model.Bool(name)
			if !found {
				return fmt.Errorf("model is missing %q", name)
			}
			val = strconv.FormatBool(v)
		}
		text.WriteString("\n (define-fun " + name + " () " + string(typ) + " " + val + ")")
	}
	text.WriteString("\n)")
	return s.emit(text.String())
}
