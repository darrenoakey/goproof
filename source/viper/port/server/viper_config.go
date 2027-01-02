// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/ViperConfig.scala

package server

import (
	"fmt"
	"os"
	"runtime"
	"slices"
	"strings"
	"time"

	"gobra-direct/viper/deps/scallop"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

type ViperConfig struct {
	*scallop.ScallopConf
	logging_levels []string
	logLevel *scallop.ScallopOption[string]
	logFile *scallop.ScallopOption[string]
	backendSpecificCache *scallop.ScallopOption[bool]
	beginnerMode *scallop.ScallopOption[bool]
	sERVER_MODE_LSP string
	sERVER_MODE_HTTP string
	server_modes []string
	serverMode *scallop.ScallopOption[string]
	singleClientMode *scallop.ScallopOption[bool]
	disableClientVersionCheck *scallop.ScallopOption[bool]
	port *scallop.ScallopOption[int]
	actorCommunicationTimeout *scallop.ScallopOption[int]
	maximumActiveJobs *scallop.ScallopOption[int]
	cacheFile *scallop.ScallopOption[string]
	nThreads *scallop.ScallopOption[int]
	disablePlugins *scallop.ScallopOption[bool]
}

// NewViperConfig declares the options. The arguments of ScallopConf.Opt are, in the order of the original parameters:
// name, short, descr, default, validate, required, argName, hidden, noshort, group and the implicit converter.
func NewViperConfig(args []string) *ViperConfig {
	c := &ViperConfig{ScallopConf: scallop.NewScallopConf(args)}

	c.logging_levels = []string{"ALL", "TRACE", "DEBUG", "INFO", "WARN", "ERROR", "OFF"}

	c.logLevel = c.ScallopConf.Opt[string]("logLevel", 0,
		fmt.Sprintf("One of the log levels: %s.", strings.Join(c.logging_levels, ",")),
		func() rt.Option[string] { return rt.Some("ERROR") },
		func(ll string) bool { return slices.Contains(c.logging_levels, strings.ToUpper(ll)) },
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.SingleArgConverter(func(level string) string { return strings.ToUpper(level) }, nil))

	c.logFile = c.ScallopConf.Opt[string]("logFile", 'l',
		"Specifies the location of the log file to be used by ViperServer and the verification "+
			"backends it creates.",
		func() rt.Option[string] {
			temp := createJournalTempFile("")
			return rt.Some(temp.ToAbsolutePath().String())
		},
		Helpers.ValidatePath,
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.StringConverter)

	c.backendSpecificCache = c.ScallopConf.Opt[bool]("backendSpecificCache", 0,
		"Use a separate cache for each backend?",
		func() rt.Option[bool] { return rt.Some(false) },
		validateAny[bool],
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.FlagConverter)

	c.beginnerMode = c.ScallopConf.Opt[bool]("beginnerMode", 0,
		"Enables beginner mode, which disables some advanced IDE features that can be confusing for new users.",
		func() rt.Option[bool] { return rt.Some(false) },
		validateAny[bool],
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.FlagConverter)

	c.sERVER_MODE_LSP = "LSP"
	c.sERVER_MODE_HTTP = "HTTP"
	c.server_modes = []string{c.sERVER_MODE_LSP, c.sERVER_MODE_HTTP}

	c.serverMode = c.ScallopConf.Opt[string]("serverMode", 0,
		fmt.Sprintf("One of the supported protocols: %s.", strings.Join(c.server_modes, ",")),
		func() rt.Option[string] { return rt.Some(c.sERVER_MODE_HTTP) },
		func(mode string) bool { return slices.Contains(c.server_modes, strings.ToUpper(mode)) },
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.SingleArgConverter(func(mode string) string { return strings.ToUpper(mode) }, nil))

	c.singleClientMode = c.ScallopConf.Opt[bool]("singleClient", 0,
		"Handles only a single client in LSP mode and terminates automatically afterwards",
		func() rt.Option[bool] { return rt.Some(false) },
		// single client can only be specified for LSP mode:
		func(input bool) bool {
			if input {
				isLSP := c.isLSP()
				if !isLSP {
					fmt.Printf("%s is only valid in server mode '%s'\n", c.singleClientMode.Name(), c.sERVER_MODE_LSP)
				}
				return isLSP
			}
			return true
		},
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.FlagConverter)

	c.disableClientVersionCheck = c.ScallopConf.Opt[bool]("disableVersionCheck", 0,
		"Disables the client's version check.",
		func() rt.Option[bool] { return rt.Some(false) },
		// version check can only be disable for LSP mode:
		func(input bool) bool {
			if input {
				isLSP := c.isLSP()
				if !isLSP {
					fmt.Printf("%s is only valid in server mode '%s'\n", c.disableClientVersionCheck.Name(), c.sERVER_MODE_LSP)
				}
				return isLSP
			}
			return true
		},
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.FlagConverter)

	c.port = c.ScallopConf.Opt[int]("port", 'p',
		"Specifies the port on which ViperServer will be started."+
			fmt.Sprintf("The port must be an integer in range [%d-%d]", SocketObj.MIN_PORT_NUMBER(), SocketObj.MAX_PORT_NUMBER())+
			"If the option is omitted, an available port will be selected automatically.",
		func() rt.Option[int] { return rt.Some(0) },
		func(p int) bool {
			return rt.TryCatch(func() bool {
				if p != 0 {
					return SocketObj.Available(p)
				}
				return true
			}, func(e error) (bool, bool) {
				fmt.Printf("Invalid port %d: %s\n", p, rt.Str(e))
				return false, true
			}, nil)
		},
		false, "arg",
		false, // hidden
		false, // noshort
		nil,
		scallop.IntConverter)

	c.actorCommunicationTimeout = c.ScallopConf.Opt[int]("actorCommunicationTimeout", 'a',
		"Specifies the maximal amount of time that actors will wait when communicating requesting messages from other actors."+
			"The number is of unit milliseconds and must be positive integer."+
			"If the option is omitted, a default timeout of 5000 milliseconds will be set.",
		func() rt.Option[int] { return rt.Some(5000) },
		validateAny[int],
		false, "arg",
		true, // hidden
		false, // noshort
		nil,
		scallop.IntConverter)

	c.maximumActiveJobs = c.ScallopConf.Opt[int]("maximumActiveJobs", 'm',
		"Specifies the maximal amount of jobs that may run concurrently."+
			"The number must be positive integer."+
			"If the option is omitted, a default number of 3 jobs will be set.",
		func() rt.Option[int] { return rt.Some(3) },
		validateAny[int],
		false, "arg",
		false, // hidden
		false, // noshort
		nil,
		scallop.IntConverter)

	c.cacheFile = c.ScallopConf.Opt[string]("cacheFile", 0,
		"Specifies the file from which the cache gets initialized on startup and to which the resulting cache gets written to."+
			"If it is not set, the cache will be initially empty and is only kept in memory, so it is not persisted during runs",
		func() rt.Option[string] { return rt.None[string]() },
		validateAny[string],
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.StringConverter)

	minNumberOfThreads := core.DefaultVerificationExecutionContextObj.MinNumberOfThreads()
	c.nThreads = c.ScallopConf.Opt[int]("nThreads", 0,
		"Maximal number of threads that should be used (not taking threads used by backend into account)\n"+
			fmt.Sprintf("Values below %d (the minimum) will be set to the minimum.\n", minNumberOfThreads)+
			fmt.Sprintf("The default value is the maximum of %d and the number of available processors", minNumberOfThreads),
		func() rt.Option[int] { return rt.Some(max(minNumberOfThreads, runtime.NumCPU())) },
		validateAny[int],
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.SingleArgConverter(func(input string) int {
			// parse option as int and check bounds
			n := stringToInt(input)
			if n < minNumberOfThreads {
				return minNumberOfThreads
			}
			return n
		}, scallop.NumberHandler[int]("Int")))

	c.disablePlugins = c.ScallopConf.Opt[bool]("disablePlugins", 0,
		"Disables all plugins.",
		func() rt.Option[bool] { return rt.Some(false) },
		validateAny[bool],
		false, "arg",
		false, // hidden
		true, // noshort
		nil,
		scallop.FlagConverter)

	// Exception handling

	// Epilogue

	c.ScallopConf.Verify()
	return c
}

// validateAny is the default of the parameter validate of ScallopConf.opt.
func validateAny[A any](A) bool { return true }

// isLSP is serverMode.map(_ == SERVER_MODE_LSP).getOrElse(false).
func (c *ViperConfig) isLSP() bool {
	mode, ok := c.serverMode.ToOption().Unpack()
	return ok && mode == c.sERVER_MODE_LSP
}

// stringToInt is StringOps.toInt.
func stringToInt(s string) int {
	return commonJavaParseInt(s)
}

// createJournalTempFile is java.io.File.createTempFile("viperserver_journal_" + System.currentTimeMillis(), ".log", directory),
// where "" stands for the default temporary-file directory.
func createJournalTempFile(directory string) *rt.Path {
	file, err := os.CreateTemp(directory, fmt.Sprintf("viperserver_journal_%d*.log", time.Now().UnixMilli()))
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	name := file.Name()
	if err := file.Close(); err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	return rt.NewPath(name)
}

func (c *ViperConfig) LogLevel() *scallop.ScallopOption[string] { return c.logLevel }
func (c *ViperConfig) LogFile() *scallop.ScallopOption[string] { return c.logFile }

func (c *ViperConfig) GetLogFileWithGuarantee() string {
	cf := Helpers.CanonizedFile(c.logFile.Apply())
	if cf.IsDirectory() {
		log := createJournalTempFile(cf.String())
		return log.String()
	}
	return cf.String()
}

func (c *ViperConfig) BackendSpecificCache() *scallop.ScallopOption[bool] { return c.backendSpecificCache }
func (c *ViperConfig) BeginnerMode() *scallop.ScallopOption[bool] { return c.beginnerMode }
func (c *ViperConfig) SERVER_MODE_LSP() string { return c.sERVER_MODE_LSP }
func (c *ViperConfig) SERVER_MODE_HTTP() string { return c.sERVER_MODE_HTTP }
func (c *ViperConfig) ServerMode() *scallop.ScallopOption[string] { return c.serverMode }
func (c *ViperConfig) SingleClientMode() *scallop.ScallopOption[bool] { return c.singleClientMode }
func (c *ViperConfig) DisableClientVersionCheck() *scallop.ScallopOption[bool] { return c.disableClientVersionCheck }
func (c *ViperConfig) Port() *scallop.ScallopOption[int] { return c.port }
func (c *ViperConfig) ActorCommunicationTimeout() *scallop.ScallopOption[int] { return c.actorCommunicationTimeout }
func (c *ViperConfig) MaximumActiveJobs() *scallop.ScallopOption[int] { return c.maximumActiveJobs }
func (c *ViperConfig) CacheFile() *scallop.ScallopOption[string] { return c.cacheFile }
func (c *ViperConfig) NThreads() *scallop.ScallopOption[int] { return c.nThreads }
func (c *ViperConfig) DisablePlugins() *scallop.ScallopOption[bool] { return c.disablePlugins }
