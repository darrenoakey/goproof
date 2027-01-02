// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silicon f6a8ac73 Silicon.scala 54203049,
// build.sbt 16502e1e, actual companion metadata val order.
// Generated BuildInfo and physical module access are actual providers;
// no invented build revision/branch or native module fallback.
package silicon

import (
    "unicode/utf8"

    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/silver"
)

type sourceDirectSiliconModuleWitness struct {
    Module func()(first,known bool)
    projectName,gitRevision,gitBranch,projectVersion func()(string,bool)
    z3,cvc5 *sourceStdIOProverModuleWitness
}
func(w *sourceDirectSiliconModuleWitness) known() bool {
    return w!=nil && w.Module!=nil && w.projectName!=nil &&
        w.gitRevision!=nil && w.gitBranch!=nil && w.projectVersion!=nil &&
        w.z3.known() && w.cvc5.known()
}

type sourceDirectSiliconModuleOwner struct {
    self *sourceDirectSiliconModuleOwner
    witness *sourceDirectSiliconModuleWitness
    name,buildRevision,buildBranch string
    buildVersion sourceoption.Option[string]
    version,copyright string
    dependencies sourcewriterlist.List[*silver.DefaultDependency]
    dummyInputFilename string
}
var sourceDirectSiliconModule *sourceDirectSiliconModuleOwner

func(m *sourceDirectSiliconModuleOwner) known() bool {
    return m!=nil && m.self==m && m==sourceDirectSiliconModule &&
        m.witness.known() && utf8.ValidString(m.name) &&
        utf8.ValidString(m.buildRevision) && utf8.ValidString(m.buildBranch) &&
        m.buildVersion.Known() && utf8.ValidString(m.version) &&
        m.dependencies.Known()
}

// Actual source module access must occur at the original first demand
// (normally Silicon construction preceding its Config). A later
// descriptor cannot fabricate a missing source module owner.
func sourceDirectSiliconModuleAccess(w *sourceDirectSiliconModuleWitness) (*sourceDirectSiliconModuleOwner,bool) {
    if !w.known() { return nil,false }
    first,known:=w.Module()
    if !known { return nil,false }
    if !first {
        prior:=sourceDirectSiliconModule
        return prior,prior.known() && prior.witness==w
    }
    if sourceDirectSiliconModule!=nil { return nil,false }
    m:=&sourceDirectSiliconModuleOwner{witness:w}
    m.self=m
    m.name,known=w.projectName()
    if !known || !utf8.ValidString(m.name) { return nil,false }
    m.buildRevision,known=w.gitRevision()
    if !known || !utf8.ValidString(m.buildRevision) { return nil,false }
    m.buildBranch,known=w.gitBranch()
    if !known || !utf8.ValidString(m.buildBranch) { return nil,false }
    // Original buildVersion Option branch, then projectVersion
    // interpolation and buildVersion.fold.
    if m.buildRevision=="" && m.buildBranch=="" {
        m.buildVersion=sourceoption.None[string]()
    } else if m.buildBranch=="master" {
        m.buildVersion=sourceoption.Some(m.buildRevision)
    } else {
        m.buildVersion=sourceoption.Some(m.buildRevision+"@"+m.buildBranch)
    }
    m.version,known=w.projectVersion()
    if !known || !utf8.ValidString(m.version) { return nil,false }
    if m.buildVersion.IsDefined() {
        m.version+=" ("+m.buildVersion.Get()+")"
    }
    m.copyright="(c) Copyright ETH Zurich 2012 - 2026"
    z3,known:=sourceStdIOProverModuleValue("Z3",w.z3)
    if !known || !sourceStdIOProverModuleKnown(z3) { return nil,false }
    cvc5,known:=sourceStdIOProverModuleValue("cvc5",w.cvc5)
    if !known || !sourceStdIOProverModuleKnown(cvc5) { return nil,false }
    m.dependencies=sourcewriterlist.Concat(z3.dependencies,cvc5.dependencies)
    if !m.dependencies.Known() { return nil,false }
    // Original methods between eager vals do not execute at module init.
    m.dummyInputFilename="dummy-file-to-prevent-cli-parser-from-complaining-about-missing-file-name.silver"
    sourceDirectSiliconModule=m
    return m,m.known()
}
