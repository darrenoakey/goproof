# deps/scallop — stand-in for org.rogach.scallop 4.0.4 (command-line parsing)

Go package `scallop` at import path `gobra-direct/viper/deps/scallop`.
Used by `viperserver/src/main/scala/viper/server/ViperConfig.scala` and the users of `ViperConfig`.
Compared with the sources of org.rogach.scallop 4.0.4 on 2026-12-29 (by reading; nothing was compiled or run).

## Mapping

| Scala | Go |
|---|---|
| `extends ScallopConf(args)` | embed `*scallop.ScallopConf`, built by `scallop.NewScallopConf(args []string)` |
| `opt[A](name, short, descr, default, validate, required, argName, hidden, noshort, group)(conv)` | `conf.Opt[A](...)` with all parameters in this order; `short` 0 = not given, `default_ func() rt.Option[A]`, `group` must be nil |
| `verify()` | `conf.Verify()` |
| `ScallopOption[A]` | `*scallop.ScallopOption[A]` |
| `o.name` / `o()` / `o.toOption` / `o.isSupplied` | `Name()` / `Apply()` / `ToOption()` / `IsSupplied()` |
| `flagConverter`, `intConverter`, `stringConverter` | `scallop.FlagConverter`, `IntConverter`, `StringConverter` |
| `singleArgConverter(conv, handler)` | `scallop.SingleArgConverter(conv, handler)`; `handler` nil = `PartialFunction.empty` |
| `numberHandler("Int")` | `scallop.NumberHandler[int]("Int")`; matches a `*rt.Throwable` named `java.lang.NumberFormatException` |

## Behaviour

* Accepted: `--name value`, `--name=value`, `-n value`, `-nvalue`, combined short flags `-abc`, `@file` / `@--` as first
  argument (read all arguments from a file / stdin), and `--` (the rest are trailing arguments).
* An option without `short` and without `noshort` answers to the first letter of its name, unless that letter is taken.
* `default_` is by-name, as in Scala: it runs once when `Verify` validates and once more when the option is first read
  (then the value is cached). A default that creates a temporary file (`logFile`) thus creates two, like the original.
* `Verify` also validates default values. Options are checked in definition order: format, required, validation.
* `--help` / `-h` as the very first argument prints the options (80 columns, sorted by name, hidden ones left out) to
  stdout and exits with 0. Elsewhere on the command line it is accepted and ignored.
* Errors print `[scallop] Error: <message>` to stderr (the name in red if stdin and stdout are terminals) and exit with 1.
  Other panics, e.g. a missing `@file`, pass through.

## Not provided, because ViperConfig does not use it

* Trailing-argument, list, property, tally, choice, number and toggle options (`--noname` belongs to `toggle` only), subcommands,
  option groups (a non-nil `group` panics), version, banner, footer, name guessing, `validateOpt` and the other cross-option checks.
  As in the original, `--version` is therefore an unknown option and every trailing argument is an excess argument.

## Remaining differences

* A converter runs each time a value is needed; Scallop caches results per argument list. The converters in use have no side effects.
* Characters outside of the Basic Multilingual Plane count as one character in short names; Scallop handles UTF-16 units, so
  `Unknown option '..'` shows half a surrogate pair there. Go strings cannot hold one.
* Colour: stdin and stdout must be terminals. That is `System.console() != null` up to Java 21; later versions can return a
  console without a terminal.
* A missing `@file` passes through as in Scallop, with the operating system's reason text as spelled by Go.
* Help sorting and trimming use Go's Unicode tables, which can be newer than the JVM's. The option names in use are ASCII.
