// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/SilverPluginManager.scala

package silver

import (
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
)

// SilverPluginManager manages the loaded plugins and executes them during the different hooks
// (see SilverPlugin).
//
// The plugins will be executed in the order as specified when creating the manager.
//
// plugins: The plugins to load.
type SilverPluginManager struct {
    sourceEmpty *sourceEmptyPluginManagerOwner
    sourceArray *sourceArrayPluginManagerOwner
	plugins []SilverPlugin
	_errors []AbstractError
}

func NewSilverPluginManager(plugins []SilverPlugin) *SilverPluginManager {
	return &SilverPluginManager{plugins: plugins, _errors: nil}
}

func (x *SilverPluginManager) Plugins() []SilverPlugin { if x.sourceArray!=nil{v,known:=sourceArrayPluginManagerFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin ArraySeq getter"})};return v.plugins.Values()};return x.plugins }

// Errors_ is the protected var _errors.
func (x *SilverPluginManager) Errors_() []AbstractError { return x.Errors() }

// Errors is the def errors = _errors.
func (x *SilverPluginManager) Errors() []AbstractError { if x.sourceArray!=nil{v,known:=sourceArrayPluginManagerFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin errors getter"})};return v.errors.Values()};return x._errors }

// FoldWithError is SilverPluginManager.foldWithError(start)(f).
func (x *SilverPluginManager) FoldWithError[T any](start T, f func(T, SilverPlugin) T) rt.Option[T] {
 if x.sourceArray!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source nonempty plugin fold callback"})}
	acc := rt.Some(start)
	for _, plugin := range x.plugins {
		if nv, ok := acc.Unpack(); ok {
			vprime := f(nv, plugin)
			if len(plugin.Errors()) == 0 {
				acc = rt.Some(vprime)
			} else {
				x._errors = rt.Concat(x._errors, plugin.Errors())
				acc = rt.None[T]()
			}
		}
	}
	return acc
}

// BeforeParse is SilverPluginManager.beforeParse(input, isImported).
func (x *SilverPluginManager) BeforeParse(input string, isImported bool) rt.Option[string] {
    if x.sourceEmpty!=nil{v,known:=sourceEmptyPluginFold(x,input);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual noPluginsManager BeforeParse"})};return sourcePDelimitedProjection(v)}
	return x.FoldWithError(input, func(acc string, plugin SilverPlugin) string {
		return plugin.BeforeParse(acc, isImported)
	})
}

// BeforeResolve is SilverPluginManager.beforeResolve(input).
func (x *SilverPluginManager) BeforeResolve(input *PProgram) rt.Option[*PProgram] {
    if x.sourceEmpty!=nil{v,known:=sourceEmptyPluginFold(x,input);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual noPluginsManager BeforeResolve"})};return sourcePDelimitedProjection(v)}
	return x.FoldWithError(input, func(acc *PProgram, plugin SilverPlugin) *PProgram {
		return plugin.BeforeResolve(acc)
	})
}

// BeforeTranslate is SilverPluginManager.beforeTranslate(input).
func (x *SilverPluginManager) BeforeTranslate(input *PProgram) rt.Option[*PProgram] {
    if x.sourceEmpty!=nil{v,known:=sourceEmptyPluginFold(x,input);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual noPluginsManager BeforeTranslate"})};return sourcePDelimitedProjection(v)}
	return x.FoldWithError(input, func(acc *PProgram, plugin SilverPlugin) *PProgram {
		return plugin.BeforeTranslate(acc)
	})
}

// BeforeMethodFilter is SilverPluginManager.beforeMethodFilter(input).
func (x *SilverPluginManager) BeforeMethodFilter(input *Program) rt.Option[*Program] {
 if x.sourceArray!=nil{v,k:=sourcePluginManagerBeforeMethodFilter(x,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin BeforeMethodFilter"})};return sourcePDelimitedProjection(v)}
    if x.sourceEmpty!=nil{v,known:=sourceEmptyPluginFold(x,input);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual noPluginsManager BeforeMethodFilter"})};return sourcePDelimitedProjection(v)}
	return x.FoldWithError(input, func(acc *Program, plugin SilverPlugin) *Program {
		return plugin.BeforeMethodFilter(acc)
	})
}

// BeforeVerify is SilverPluginManager.beforeVerify(input).
func (x *SilverPluginManager) BeforeVerify(input *Program) rt.Option[*Program] {
 if x.sourceArray!=nil{v,k:=sourcePluginManagerBeforeVerify(x,input,sourcePrettyRenderDecreases);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin BeforeVerify"})};return sourcePDelimitedProjection(v)}
    if x.sourceEmpty!=nil{v,known:=sourceEmptyPluginFold(x,input);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual noPluginsManager BeforeVerify"})};return sourcePDelimitedProjection(v)}
	return x.FoldWithError(input, func(acc *Program, plugin SilverPlugin) *Program {
		return plugin.BeforeVerify(acc)
	})
}

// MapEntityVerificationResult is SilverPluginManager.mapEntityVerificationResult(entity, input).
func (x *SilverPluginManager) MapEntityVerificationResult(entity Entity, input VerificationResult) VerificationResult {
 if x.sourceArray!=nil||x.sourceEmpty!=nil{v,k:=sourcePluginMapEntity(x,entity,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin MapEntityVerificationResult fold"})};return v}
	acc := input
	for _, plugin := range x.plugins {
		acc = plugin.MapEntityVerificationResult(entity, acc)
	}
	return acc
}

// MapVerificationResult is SilverPluginManager.mapVerificationResult(program, input).
func (x *SilverPluginManager) MapVerificationResult(program *Program, input VerificationResult) VerificationResult {
 if x.sourceArray!=nil||x.sourceEmpty!=nil{v,k:=sourcePluginMapProgram(x,program,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin MapVerificationResult fold"})};return v}
	acc := input
	for _, plugin := range x.plugins {
		acc = plugin.MapVerificationResult(program, acc)
	}
	return acc
}

// BeforeFinish is SilverPluginManager.beforeFinish(input).
func (x *SilverPluginManager) BeforeFinish(input VerificationResult) VerificationResult {
 if x.sourceArray!=nil||x.sourceEmpty!=nil{v,k:=sourcePluginBeforeFinish(x,input);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source plugin BeforeFinish fold"})};return v}
	acc := input
	for _, plugin := range x.plugins {
		acc = plugin.BeforeFinish(acc)
	}
	return acc
}

// SilverPluginManagerObjT is the object SilverPluginManager. It provides a method to construct a SilverPluginManager from a string
// (for example from a program argument).
// The string contains one or more class names of plugins to load.
//
// The names of different plugins can be separated by a colon (':').
// The order of the plugins will be kept the same as in the string.
//
// The plugins to load have to be on the classpath.
// The name of the plugin should be the fully qualified name of the class.
// Assuming two plugins called viper.silver.plugin.ARP and ch.ethz.inf.pm.SamplePlugin the SilverPluginManager
// can be constructed as: SilverPluginManager("viper.silver.plugin.ARP:ch.ethz.inf.pm.SamplePlugin")
type SilverPluginManagerObjT struct{ _ byte }

var SilverPluginManagerObj = &SilverPluginManagerObjT{}

// Apply is SilverPluginManager.apply(pluginArg)(reporter, logger, cmdArgs, fp).
func (*SilverPluginManagerObjT) Apply(pluginArg rt.Option[string], reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) *SilverPluginManager {
	if plugins, ok := pluginArg.Unpack(); ok {
		return NewSilverPluginManager(SilverPluginManagerObj.ResolveAll(plugins, reporter, logger, cmdArgs, fp))
	}
	return NewSilverPluginManager([]SilverPlugin{})
}

// Apply2 is SilverPluginManager.apply() = new SilverPluginManager(Seq()).
func (*SilverPluginManagerObjT) Apply2() *SilverPluginManager {
	return NewSilverPluginManager([]SilverPlugin{})
}

// ResolveAll: def resolveAll(pluginArg)(reporter, logger, cmdArgs, fp): Seq[SilverPlugin].
func (o *SilverPluginManagerObjT) ResolveAll(pluginArg string, reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) []SilverPlugin {
	var out []SilverPlugin
	for _, p := range rt.JavaSplit(pluginArg, ":") {
		if v, ok := o.Resolve(p, reporter, logger, cmdArgs, fp).Unpack(); ok {
			out = append(out, v)
		}
	}
	return out
}

// PluginClass holds the constructors getConstructor can find on a plugin class;
// a nil field is a NoSuchMethodException.
type PluginClass struct {
	// NewWithArgs is the constructor (Reporter, Logger, SilFrontendConfig, FastParser).
	NewWithArgs func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any
	// New is the parameterless constructor.
	New func() any
}

var pluginClasses = rt.NewSyncMap[string, PluginClass]()

// RegisterPluginClass makes a plugin class available under its JVM class name.
// Go cannot look classes up by name, so this registry is what Class.forName
// consults. The plugins of this package are registered below; a plugin of another
// package registers itself from an init function.
func RegisterPluginClass(clazzName string, c PluginClass) { pluginClasses.Put(clazzName, c) }

func init() {
	RegisterPluginClass("viper.silver.plugin.PluginTemplate", PluginClass{New: func() any { return NewPluginTemplate() }})
	RegisterPluginClass("viper.silver.plugin.sif.SIFPlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewSIFPlugin(reporter, logger, cmdArgs, fp)
	}})
	RegisterPluginClass("viper.silver.plugin.standard.adt.AdtPlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewAdtPlugin(reporter, logger, cmdArgs, fp)
	}})
	RegisterPluginClass("viper.silver.plugin.standard.arp.ARPPlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewARPPlugin(reporter, logger, cmdArgs, fp)
	}})
	RegisterPluginClass("viper.silver.plugin.standard.predicateinstance.PredicateInstancePlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewPredicateInstancePlugin(reporter, logger, cmdArgs, fp)
	}})
	RegisterPluginClass("viper.silver.plugin.standard.refute.RefutePlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewRefutePlugin(reporter, logger, cmdArgs, fp)
	}})
	RegisterPluginClass("viper.silver.plugin.standard.smoke.SmokeDetectionPlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewSmokeDetectionPlugin(reporter, logger, cmdArgs, fp)
	}})
	RegisterPluginClass("viper.silver.plugin.standard.termination.TerminationPlugin", PluginClass{NewWithArgs: func(reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) any {
		return NewTerminationPlugin(reporter, logger, cmdArgs, fp)
	}})
}

// Resolve tries to create an instance of the plugin class.
//
// Plugins with a constructor taking (Reporter, Logger, SilFrontendConfig, FastParser) receive those
// objects; all others are created with their parameterless constructor.
//
// It panics with PluginNotFoundException if the class is not found, PluginWrongTypeException if the
// class does not extend SilverPlugin, and PluginWrongArgsException if neither constructor exists.
func (*SilverPluginManagerObjT) Resolve(clazzName string, reporter Reporter, logger *logging.Logger, cmdArgs SilFrontendConfig, fp *FastParser) rt.Option[SilverPlugin] {
	clazz := rt.None[any]()
	if c, ok := pluginClasses.Lookup(clazzName); ok {
		switch {
		case c.NewWithArgs != nil:
			clazz = rt.Some(c.NewWithArgs(reporter, logger, cmdArgs, fp))
		case c.New != nil:
			clazz = rt.Some(c.New())
		default:
			panic(NewPluginWrongArgsException(clazzName))
		}
	}
	return pluginFromInstance(clazzName, clazz)
}

// Resolve2: def resolve(clazzName: String): Some[SilverPlugin], using the parameterless constructor only. Use this version only for
// testing and in contexts where Silver's IO is not available.
func (*SilverPluginManagerObjT) Resolve2(clazzName string) rt.Option[SilverPlugin] {
	clazz := rt.None[any]()
	if c, ok := pluginClasses.Lookup(clazzName); ok {
		if c.New == nil {
			panic(NewPluginWrongArgsException(clazzName))
		}
		clazz = rt.Some(c.New())
	}
	return pluginFromInstance(clazzName, clazz)
}

// pluginFromInstance is the `clazz match` that ends both resolve overloads.
func pluginFromInstance(clazzName string, clazz rt.Option[any]) rt.Option[SilverPlugin] {
	instance, ok := clazz.Unpack()
	if !ok {
		panic(NewPluginNotFoundException(clazzName))
	}
	if p, ok := instance.(SilverPlugin); ok {
		return rt.Some(p)
	}
	panic(NewPluginWrongTypeException(rt.JavaClassName("viper.silver.plugin", instance)))
}

// PluginException: class PluginException extends Exception.
type PluginException interface {
	error
	Is_PluginException()
	GetMessage() string
}

type PluginExceptionBase struct{ rt.Throwable }

func (*PluginExceptionBase) Is_PluginException() {}

type PluginExceptionImpl struct{ PluginExceptionBase }

func NewPluginException() PluginException {
	return &PluginExceptionImpl{PluginExceptionBase{rt.NewThrowable("viper.silver.plugin.SilverPluginManager$PluginException", "")}}
}

type PluginNotFoundException struct {
	PluginExceptionBase
	name string
}

func NewPluginNotFoundException(name string) *PluginNotFoundException {
	return &PluginNotFoundException{PluginExceptionBase{rt.NewThrowable("viper.silver.plugin.SilverPluginManager$PluginNotFoundException", "")}, name}
}

func (x *PluginNotFoundException) Name() string { return x.name }
func (x *PluginNotFoundException) String() string {
	return "Plugin " + x.name + " not found."
}
func (x *PluginNotFoundException) Error() string          { return x.String() }
func (*PluginNotFoundException) ProductPrefix() string    { return "PluginNotFoundException" }
func (x *PluginNotFoundException) ProductElements() []any { return []any{x.name} }

type PluginWrongTypeException struct {
	PluginExceptionBase
	name string
}

func NewPluginWrongTypeException(name string) *PluginWrongTypeException {
	return &PluginWrongTypeException{PluginExceptionBase{rt.NewThrowable("viper.silver.plugin.SilverPluginManager$PluginWrongTypeException", "")}, name}
}

func (x *PluginWrongTypeException) Name() string { return x.name }
func (x *PluginWrongTypeException) String() string {
	return "Plugin " + x.name + " has wrong type."
}
func (x *PluginWrongTypeException) Error() string          { return x.String() }
func (*PluginWrongTypeException) ProductPrefix() string    { return "PluginWrongTypeException" }
func (x *PluginWrongTypeException) ProductElements() []any { return []any{x.name} }

type PluginWrongArgsException struct {
	PluginExceptionBase
	name string
}

func NewPluginWrongArgsException(name string) *PluginWrongArgsException {
	return &PluginWrongArgsException{PluginExceptionBase{rt.NewThrowable("viper.silver.plugin.SilverPluginManager$PluginWrongArgsException", "")}, name}
}

func (x *PluginWrongArgsException) Name() string { return x.name }
func (x *PluginWrongArgsException) String() string {
	return "Plugin " + x.name + " does not implement a constructor with the required signature."
}
func (x *PluginWrongArgsException) Error() string          { return x.String() }
func (*PluginWrongArgsException) ProductPrefix() string    { return "PluginWrongArgsException" }
func (x *PluginWrongArgsException) ProductElements() []any { return []any{x.name} }
