# deps/logging — stand-in for logback-classic, slf4j-api and scalalogging

Go package `logging` at import path `gobra-direct/viper/deps/logging`.
Replaces the Scala/Java symbols used by Viper (upstream usage counted in silicon/silver/src/main and viperserver src/main).

## Mapping

| Scala / Java | Go |
|---|---|
| `LoggerFactory.getLogger(name).asInstanceOf[Logger]` | `logging.GetLogger(name) *Logger` |
| `LoggerFactory.getILoggerFactory.asInstanceOf[LoggerContext]` | `logging.GetILoggerFactory() *LoggerContext` |
| `LoggerContext#getLogger(name)` | `(*LoggerContext).GetLogger(name)` |
| `Logger.debug/trace/info/warn/error(msg)` | `(*Logger).Debug(msg string, cause ...error)` (same for Trace, Info, Warn, Error) |
| `logger.error(msg, throwable)` | `logger.Error(msg, err)` (the optional trailing `error` is the cause; logged after the message) |
| `logger.setLevel(l)` / `getLevel` / `setAdditive` / `isAdditive` | `SetLevel(Level)`, `GetLevel() Level`, `SetAdditive(bool)`, `IsAdditive() bool` |
| `logger.addAppender(a)` / `iteratorForAppenders()` | `AddAppender(Appender)`, `IteratorForAppenders() []Appender` |
| `logger.getName` (`.name`) | `GetName() string` |
| `Level.toLevel(s)` / `toLevel(s)` | `ToLevel(s string, def Level) Level` (case-insensitive; unknown -> `def`) |
| `Level.OFF/ERROR/WARN/INFO/DEBUG/TRACE/ALL` | `LevelOff/LevelError/LevelWarn/LevelInfo/LevelDebug/LevelTrace/LevelAll` |
| Java `null` level | `LevelNull` (Logger unset; `SetLevel(LevelNull)` resets to inherited) |
| `ILoggingEvent` | `*LoggingEvent` with `GetMessage() string`, `GetLevel() Level`, `GetLoggerName() string`, `GetThrowable() error` |
| `UnsynchronizedAppenderBase[ILoggingEvent]` | embed `logging.AppenderBase`; implement `Append(*LoggingEvent)` on the outer struct |
| `Appender` interface | `Append(*LoggingEvent)`, `SetContext(*LoggerContext)`, `Start()`, `Stop()` |
| `ConsoleAppender[ILoggingEvent]` | `&ConsoleAppender{}`; `SetTarget("System.out" or "System.err")`, `SetEncoder(*PatternLayoutEncoder)`, `SetContext`, `Start` |
| `FileAppender[ILoggingEvent]` | `&FileAppender{}`; `SetFile(path)`, `SetEncoder`, `SetContext`, `Start` (opens in append mode, creating parent dirs) |
| `PatternLayoutEncoder` | `&PatternLayoutEncoder{}`; `SetPattern(string)`, `SetContext`, `Start`, `Encode(*LoggingEvent) string` |
| `ch.qos.logback.classic.Logger` root | `ROOT` logger created by `NewLoggerContext()` |
| `scalalogging.Logger(l)` / `LazyLogging` | `logging.Wrap(l) *Logger` is the identity; `LazyLogging` becomes a `logger` field set to `logging.GetLogger(<fully qualified class name>)` |

## Stand-in behaviour (deliberate, documented)

* Hierarchy: a logger's effective level is its own level, else the nearest existing ancestor by dotted name, else root. Appenders are inherited up the chain while `additive` is true (logback semantics).
* Default context (`NewLoggerContext`) mirrors `silicon/src/main/resources/logback.xml`: root level INFO, one console appender to System.out with pattern `%msg%n`.
* Pattern language implemented: literal text, `%n`, `%msg`/`%m`, `%level`/`%p`, `%logger{N}`, `%date`, `%thread`, `%file`, `%line`, with `%-Nconv` left-justified padding. Any other conversion makes `SetPattern` panic (fail closed).
* `%thread` is always `"main"` (Go has no thread names). `%file`/`%line` come from `runtime.Caller` at the logging call site.
* A logged throwable (cause) is appended after the message as `"\n" + cause.Error()`.
* I/O errors from writing appenders are discarded, as logback does (it records them in its internal status).
* All operations are safe for concurrent use.
