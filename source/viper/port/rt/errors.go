package rt

import (
	"errors"
	"fmt"
	"io"
	"path/filepath"
	"runtime"
	"strings"
)

// Throwable is the common part of translated JVM exceptions.
type Throwable struct {
	Name  string
	Msg   string
	Cause error
	stack []uintptr // captured at construction, like fillInStackTrace
}

// NewThrowable is the java.lang.Throwable part of an exception. Call it directly
// from the exported constructor of the exception type.
func NewThrowable(name, msg string) Throwable {
	pcs := make([]uintptr, 64)
	// Skip runtime.Callers, NewThrowable and the exported constructor.
	return Throwable{Name: name, Msg: msg, stack: pcs[:runtime.Callers(3, pcs)]}
}

// StackTrace is getStackTrace, innermost frame first.
func (t *Throwable) StackTrace() []string { return renderStack(t.stack) }

func renderStack(pcs []uintptr) []string {
	var out []string
	frames := runtime.CallersFrames(pcs)
	for {
		f, more := frames.Next()
		if f.Function != "" && !strings.HasPrefix(f.Function, "runtime.") {
			out = append(out, fmt.Sprintf("%s(%s:%d)", f.Function, filepath.Base(f.File), f.Line))
		}
		if !more {
			return out
		}
	}
}

// StackTraceOf returns the frames recorded in e, or those of the caller when e
// is a plain Go error, which records none.
func StackTraceOf(e any) []string {
	if err, ok := e.(error); ok {
		var t interface{ StackTrace() []string }
		if errors.As(err, &t) {
			if st := t.StackTrace(); len(st) > 0 {
				return st
			}
		}
	}
	pcs := make([]uintptr, 64)
	return renderStack(pcs[:runtime.Callers(2, pcs)])
}

// PrintStackTrace is e.printStackTrace(w).
func PrintStackTrace(w io.Writer, e any) {
	fmt.Fprintln(w, Str(e))
	for _, f := range StackTraceOf(e) {
		fmt.Fprintln(w, "\tat "+f)
	}
	if err, ok := e.(error); ok {
		if cause := errors.Unwrap(err); cause != nil {
			fmt.Fprint(w, "Caused by: ")
			PrintStackTrace(w, cause)
		}
	}
}

func (t *Throwable) Error() string {
	if t.Msg == "" {
		return t.Name
	}
	return t.Name + ": " + t.Msg
}
func (t *Throwable) GetMessage() string { return t.Msg }
func (t *Throwable) Unwrap() error      { return t.Cause }

type Exception struct{ Throwable }
type RuntimeException struct{ Throwable }
type AssertionError struct{ Throwable }
type IllegalArgumentException struct{ Throwable }
type IllegalStateException struct{ Throwable }
type ClassCastException struct{ Throwable }
type NoSuchElementException struct{ Throwable }
type NotImplementedError struct{ Throwable }
type MatchError struct{ Throwable }
type IOException struct{ Throwable }

func NewException(m string) *Exception {
	return &Exception{NewThrowable("java.lang.Exception", m)}
}
func NewRuntimeException(m string) *RuntimeException {
	return &RuntimeException{NewThrowable("java.lang.RuntimeException", m)}
}
func NewAssertionError(m string) *AssertionError {
	return &AssertionError{NewThrowable("java.lang.AssertionError", m)}
}
func NewIllegalArgumentException(m string) *IllegalArgumentException {
	return &IllegalArgumentException{NewThrowable("java.lang.IllegalArgumentException", m)}
}
func NewIllegalStateException(m string) *IllegalStateException {
	return &IllegalStateException{NewThrowable("java.lang.IllegalStateException", m)}
}
func NewClassCastException(m string) *ClassCastException {
	return &ClassCastException{NewThrowable("java.lang.ClassCastException", m)}
}
func NewNoSuchElementException(m string) *NoSuchElementException {
	return &NoSuchElementException{NewThrowable("java.util.NoSuchElementException", m)}
}
func NewNotImplementedError(m string) *NotImplementedError {
	return &NotImplementedError{NewThrowable("scala.NotImplementedError", m)}
}
func NewIOException(m string) *IOException {
	return &IOException{NewThrowable("java.io.IOException", m)}
}
func NewMatchError(x any) *MatchError {
	return &MatchError{NewThrowable("scala.MatchError", fmt.Sprintf("%s (of class %T)", Str(x), x))}
}

func Assert(cond bool, msg func() string) {
	if !cond {
		m := "assertion failed"
		if msg != nil {
			m += ": " + msg()
		}
		panic(NewAssertionError(m))
	}
}

func Require(cond bool, msg func() string) {
	if !cond {
		m := "requirement failed"
		if msg != nil {
			m += ": " + msg()
		}
		panic(NewIllegalArgumentException(m))
	}
}

// AsError converts a recovered panic value to an error.
func AsError(r any) error {
	if e, ok := r.(error); ok {
		return e
	}
	return NewRuntimeException(fmt.Sprint(r))
}

// TryCatch is try/catch/finally as an expression. handler reports whether it
// handled the exception; otherwise the original panic continues.
func TryCatch[T any](body func() T, handler func(error) (T, bool), finally func()) (result T) {
	if finally != nil {
		defer finally()
	}
	if handler != nil {
		defer func() {
			if r := recover(); r != nil {
				v, ok := handler(AsError(r))
				if !ok {
					panic(r)
				}
				result = v
			}
		}()
	}
	return body()
}

// Try is scala.util.Try: the error is nil on Success.
func Try[T any](body func() T) (v T, err error) {
	defer func() {
		if r := recover(); r != nil {
			err = AsError(r)
		}
	}()
	return body(), nil
}
