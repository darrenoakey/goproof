// Stand-in for logback-classic, slf4j-api and scalalogging as used by Viper.
// The API is documented in API.md in this directory.
//
// Source: deps logging (library stand-in, not a Viper source file)

package logging

import (
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"time"
)

// Level mirrors ch.qos.logback.classic.Level. LevelNull stands for Java null (unset).
type Level int

const (
	LevelAll   Level = math.MinInt32
	LevelTrace Level = 5000
	LevelDebug Level = 10000
	LevelInfo  Level = 20000
	LevelWarn  Level = 30000
	LevelError Level = 40000
	LevelOff   Level = math.MaxInt32
	LevelNull  Level = math.MinInt32 + 1
)

func (l Level) String() string {
	switch l {
	case LevelAll:
		return "ALL"
	case LevelTrace:
		return "TRACE"
	case LevelDebug:
		return "DEBUG"
	case LevelInfo:
		return "INFO"
	case LevelWarn:
		return "WARN"
	case LevelError:
		return "ERROR"
	case LevelOff:
		return "OFF"
	case LevelNull:
		return "null"
	}
	return fmt.Sprintf("Level(%d)", int(l))
}

// ToLevel is Level.toLevel(String, default): case-insensitive; unknown names give def.
func ToLevel(s string, def Level) Level {
	switch strings.ToUpper(s) {
	case "ALL":
		return LevelAll
	case "TRACE":
		return LevelTrace
	case "DEBUG":
		return LevelDebug
	case "INFO":
		return LevelInfo
	case "WARN":
		return LevelWarn
	case "ERROR":
		return LevelError
	case "OFF":
		return LevelOff
	}
	return def
}

// LoggingEvent is ILoggingEvent: one record handed to the appenders.
type LoggingEvent struct {
	loggerName string
	level      Level
	message    string
	cause      error
	thread     string
	time       time.Time
	file       string
	line       int
}

func (e *LoggingEvent) GetMessage() string    { return e.message }
func (e *LoggingEvent) GetLevel() Level       { return e.level }
func (e *LoggingEvent) GetLoggerName() string { return e.loggerName }
func (e *LoggingEvent) GetThrowable() error   { return e.cause }

// Appender receives logging events.
type Appender interface {
	Append(event *LoggingEvent)
	SetContext(ctx *LoggerContext)
	Start()
	Stop()
}

// AppenderBase is UnsynchronizedAppenderBase: state shared by appenders.
// Embedders implement Append on their own struct.
type AppenderBase struct {
	context *LoggerContext
	started bool
}

func (a *AppenderBase) SetContext(ctx *LoggerContext) { a.context = ctx }
func (a *AppenderBase) GetContext() *LoggerContext    { return a.context }
func (a *AppenderBase) Start()                        { a.started = true }
func (a *AppenderBase) Stop()                         { a.started = false }
func (a *AppenderBase) IsStarted() bool               { return a.started }

// PatternLayoutEncoder renders events with a logback pattern.
type PatternLayoutEncoder struct {
	context *LoggerContext
	started bool
	pattern string
	parts   []func(*LoggingEvent) string
}

func (p *PatternLayoutEncoder) SetContext(ctx *LoggerContext) { p.context = ctx }
func (p *PatternLayoutEncoder) Start()                        { p.started = true }

// SetPattern compiles the pattern; unsupported conversions panic.
func (p *PatternLayoutEncoder) SetPattern(pattern string) {
	p.pattern = pattern
	p.parts = compilePattern(pattern)
}

// Encode renders the event, appending the cause text when there is one.
func (p *PatternLayoutEncoder) Encode(e *LoggingEvent) string {
	var b strings.Builder
	for _, part := range p.parts {
		b.WriteString(part(e))
	}
	if e.cause != nil {
		b.WriteString("\n")
		b.WriteString(e.cause.Error())
		b.WriteString("\n")
	}
	return b.String()
}

func compilePattern(pattern string) []func(*LoggingEvent) string {
	var out []func(*LoggingEvent) string
	var lit strings.Builder
	flush := func() {
		if lit.Len() > 0 {
			s := lit.String()
			out = append(out, func(*LoggingEvent) string { return s })
			lit.Reset()
		}
	}
	for i := 0; i < len(pattern); i++ {
		c := pattern[i]
		if c != '%' {
			lit.WriteByte(c)
			continue
		}
		flush()
		i++
		left := false
		if i < len(pattern) && pattern[i] == '-' {
			left = true
			i++
		}
		pad := 0
		for i < len(pattern) && pattern[i] >= '0' && pattern[i] <= '9' {
			pad = pad*10 + int(pattern[i]-'0')
			i++
		}
		start := i
		for i < len(pattern) && isLetter(pattern[i]) {
			i++
		}
		word := pattern[start:i]
		arg := ""
		if i < len(pattern) && pattern[i] == '{' {
			end := strings.IndexByte(pattern[i:], '}')
			if end < 0 {
				panic(fmt.Sprintf("logging: unterminated '{' in pattern %q", pattern))
			}
			arg = pattern[i+1 : i+end]
			i += end + 1
		}
		i--
		conv := converter(word, arg)
		if pad > 0 {
			inner := conv
			conv = func(e *LoggingEvent) string {
				s := inner(e)
				if len(s) >= pad {
					return s
				}
				fill := strings.Repeat(" ", pad-len(s))
				if left {
					return s + fill
				}
				return fill + s
			}
		}
		out = append(out, conv)
	}
	flush()
	return out
}

func isLetter(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z')
}

func converter(word, arg string) func(*LoggingEvent) string {
	switch word {
	case "n":
		return func(*LoggingEvent) string { return "\n" }
	case "msg", "m", "message":
		return func(e *LoggingEvent) string { return e.message }
	case "level", "p":
		return func(e *LoggingEvent) string { return e.level.String() }
	case "logger", "lo":
		width := 0
		if arg != "" {
			n, err := strconv.Atoi(arg)
			if err != nil {
				panic(fmt.Sprintf("logging: bad logger width %q", arg))
			}
			width = n
		}
		return func(e *LoggingEvent) string { return abbreviate(e.loggerName, width) }
	case "date", "d":
		return func(e *LoggingEvent) string { return e.time.Format("2006-01-02 15:04:05,000") }
	case "thread", "t":
		return func(e *LoggingEvent) string { return e.thread }
	case "file", "F":
		return func(e *LoggingEvent) string { return e.file }
	case "line", "L":
		return func(e *LoggingEvent) string { return strconv.Itoa(e.line) }
	}
	panic(fmt.Sprintf("logging: unsupported pattern conversion %%%s", word))
}

// abbreviate shortens leading dotted segments to their first character until
// the name fits in width (logback %logger{N}). width <= 0 keeps the full name.
func abbreviate(name string, width int) string {
	if width <= 0 || len(name) <= width {
		return name
	}
	parts := strings.Split(name, ".")
	for i := 0; i < len(parts)-1 && len(strings.Join(parts, ".")) > width; i++ {
		if len(parts[i]) > 0 {
			parts[i] = parts[i][:1]
		}
	}
	return strings.Join(parts, ".")
}

// ConsoleAppender writes to System.out or System.err.
type ConsoleAppender struct {
	AppenderBase
	target  string
	encoder *PatternLayoutEncoder
	mu      sync.Mutex
}

func (c *ConsoleAppender) SetTarget(target string) { c.target = target }
func (c *ConsoleAppender) SetEncoder(e *PatternLayoutEncoder) {
	c.encoder = e
}

func (c *ConsoleAppender) Start() {
	c.AppenderBase.Start()
}

func (c *ConsoleAppender) Append(event *LoggingEvent) {
	if !c.IsStarted() {
		return
	}
	var w io.Writer
	switch c.target {
	case "", "System.out":
		w = os.Stdout
	case "System.err":
		w = os.Stderr
	default:
		panic(fmt.Sprintf("logging: unsupported console target %q", c.target))
	}
	c.mu.Lock()
	defer c.mu.Unlock()
	// Like logback, write failures go to its internal status, not to the caller.
	_, _ = io.WriteString(w, c.encoder.Encode(event))
}

// FileAppender appends events to a file, creating parent directories.
type FileAppender struct {
	AppenderBase
	file    string
	encoder *PatternLayoutEncoder
	fh      *os.File
	mu      sync.Mutex
}

func (f *FileAppender) SetFile(file string) { f.file = file }
func (f *FileAppender) SetEncoder(e *PatternLayoutEncoder) {
	f.encoder = e
}

func (f *FileAppender) Start() {
	if err := os.MkdirAll(filepath.Dir(f.file), 0o755); err != nil {
		panic(fmt.Sprintf("logging: cannot create directory for %q: %v", f.file, err))
	}
	fh, err := os.OpenFile(f.file, os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o644)
	if err != nil {
		panic(fmt.Sprintf("logging: cannot open %q: %v", f.file, err))
	}
	f.fh = fh
	f.AppenderBase.Start()
}

func (f *FileAppender) Stop() {
	f.mu.Lock()
	defer f.mu.Unlock()
	if f.fh != nil {
		_ = f.fh.Close()
		f.fh = nil
	}
	f.AppenderBase.Stop()
}

func (f *FileAppender) Append(event *LoggingEvent) {
	if !f.IsStarted() {
		return
	}
	f.mu.Lock()
	defer f.mu.Unlock()
	_, _ = io.WriteString(f.fh, f.encoder.Encode(event))
}

// LoggerContext owns the named loggers and the root logger.
type LoggerContext struct {
	mu      sync.Mutex
	loggers map[string]*Logger
	root    *Logger
}

const rootName = "ROOT"

// NewLoggerContext builds a context with the default configuration from
// silicon/src/main/resources/logback.xml: root INFO, console appender, "%msg%n".
func NewLoggerContext() *LoggerContext {
	c := &LoggerContext{loggers: map[string]*Logger{}}
	c.root = &Logger{name: rootName, ctx: c, level: LevelInfo, additive: true}
	c.loggers[rootName] = c.root

	enc := &PatternLayoutEncoder{}
	enc.SetContext(c)
	enc.SetPattern("%msg%n")
	enc.Start()

	console := &ConsoleAppender{}
	console.SetContext(c)
	console.SetTarget("System.out")
	console.SetEncoder(enc)
	console.Start()

	c.root.appenders = []Appender{console}
	return c
}

var defaultContext = NewLoggerContext()

// GetILoggerFactory returns the process-wide context (LoggerFactory.getILoggerFactory).
func GetILoggerFactory() *LoggerContext { return defaultContext }

// GetLogger returns the logger with the given name in the process-wide context.
func GetLogger(name string) *Logger { return defaultContext.GetLogger(name) }

// GetLogger returns the named logger, creating it on first use.
func (c *LoggerContext) GetLogger(name string) *Logger {
	c.mu.Lock()
	defer c.mu.Unlock()
	if l, ok := c.loggers[name]; ok {
		return l
	}
	l := &Logger{name: name, ctx: c, level: LevelNull, additive: true}
	c.loggers[name] = l
	return l
}

// parentOf returns the nearest existing dotted ancestor, or root. Caller holds c.mu.
func (c *LoggerContext) parentOf(l *Logger) *Logger {
	if l == c.root {
		return nil
	}
	name := l.name
	for {
		i := strings.LastIndexByte(name, '.')
		if i < 0 {
			return c.root
		}
		name = name[:i]
		if p, ok := c.loggers[name]; ok {
			return p
		}
	}
}

// effectiveLevel walks up the hierarchy. Caller holds c.mu.
func (c *LoggerContext) effectiveLevel(l *Logger) Level {
	for cur := l; cur != nil; cur = c.parentOf(cur) {
		if cur.level != LevelNull {
			return cur.level
		}
	}
	return LevelInfo
}

// appendersFor collects the appenders of l and, while additive, its ancestors. Caller holds c.mu.
func (c *LoggerContext) appendersFor(l *Logger) []Appender {
	var out []Appender
	for cur := l; cur != nil; cur = c.parentOf(cur) {
		out = append(out, cur.appenders...)
		if !cur.additive {
			break
		}
	}
	return out
}

// Logger is a named logger in a LoggerContext.
type Logger struct {
	name      string
	ctx       *LoggerContext
	level     Level
	additive  bool
	appenders []Appender
}

// Wrap is the identity: scalalogging.Logger(l) wraps the same underlying logger.
func Wrap(l *Logger) *Logger { return l }

func (l *Logger) GetName() string {
	return l.name
}

// GetLevel returns the level set on this logger, or LevelNull when unset.
func (l *Logger) GetLevel() Level {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	return l.level
}

// IsDebugEnabled reports whether a debug message of this logger would be logged.
func (l *Logger) IsDebugEnabled() bool { return l.isEnabled(LevelDebug) }

// IsTraceEnabled reports whether a trace message of this logger would be logged.
func (l *Logger) IsTraceEnabled() bool { return l.isEnabled(LevelTrace) }

func (l *Logger) isEnabled(level Level) bool {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	return level >= l.ctx.effectiveLevel(l)
}

func (l *Logger) SetLevel(level Level) {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	l.level = level
}

func (l *Logger) IsAdditive() bool {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	return l.additive
}

func (l *Logger) SetAdditive(additive bool) {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	l.additive = additive
}

func (l *Logger) AddAppender(a Appender) {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	l.appenders = append(l.appenders, a)
}

// IteratorForAppenders returns a copy of this logger's own appenders.
func (l *Logger) IteratorForAppenders() []Appender {
	l.ctx.mu.Lock()
	defer l.ctx.mu.Unlock()
	return append([]Appender(nil), l.appenders...)
}

func (l *Logger) Trace(msg string, cause ...error) { l.log(LevelTrace, msg, cause) }
func (l *Logger) Debug(msg string, cause ...error) { l.log(LevelDebug, msg, cause) }
func (l *Logger) Info(msg string, cause ...error)  { l.log(LevelInfo, msg, cause) }
func (l *Logger) Warn(msg string, cause ...error)  { l.log(LevelWarn, msg, cause) }
func (l *Logger) Error(msg string, cause ...error) { l.log(LevelError, msg, cause) }

// log is called from the public level methods, so its caller is two frames up.
func (l *Logger) log(level Level, msg string, cause []error) {
	c := l.ctx
	c.mu.Lock()
	if level < c.effectiveLevel(l) {
		c.mu.Unlock()
		return
	}
	apps := c.appendersFor(l)
	c.mu.Unlock()
	if len(apps) == 0 {
		return
	}
	ev := &LoggingEvent{
		loggerName: l.name,
		level:      level,
		message:    msg,
		thread:     "main",
		time:       time.Now(),
	}
	if len(cause) > 0 {
		ev.cause = cause[0]
	}
	if _, file, line, ok := runtime.Caller(2); ok {
		ev.file = file
		ev.line = line
	} else {
		ev.file = "?"
	}
	for _, a := range apps {
		a.Append(ev)
	}
}
