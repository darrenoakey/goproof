// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.
//
// Original selected Silver 0fc31d20 SilFrontEndConfig.scala 8caa794d
// actual exit def and error var getter on the retained source base.
package silver

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

func(c *sourceSilFrontendConfig) ScopedSiliconSourceExit()(bool,bool) {
    if !c.known() || c.projectName!="Silicon" { return false,false }
    return c.shouldExit()
}
func(c *sourceSilFrontendConfig) ScopedSiliconSourceError()(sourceoption.Option[string],bool) {
    if !c.known() || c.projectName!="Silicon" { return sourceoption.Option[string]{},false }
    return c.error,true
}

func(c *sourceSilFrontendConfig) ScopedSiliconSourceProjectName()(string,bool) {
    if !c.known() || c.projectName!="Silicon" { return "",false }
    return c.projectName,true
}

func(c *sourceSilFrontendConfig) ScopedSiliconSourceArguments()(sourcewriterlist.List[string],bool) {
    if !c.known() || c.projectName!="Silicon" { return sourcewriterlist.List[string]{},false }
    return c.args,true
}
