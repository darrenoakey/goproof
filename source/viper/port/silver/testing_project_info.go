// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/testing/ProjectInfo.scala

package silver

import "strings"

// ProjectInfo holds information about the projects under the test.
//
// projectNames: a list of tested projects
type ProjectInfo struct {
	projectNames []string
	// fullName is a string representing all projects being tested.
	fullName string
}

func NewProjectInfo(projectNames []string) *ProjectInfo {
	return &ProjectInfo{projectNames: append([]string(nil), projectNames...), fullName: strings.Join(projectNames, "-")}
}

func (p *ProjectInfo) ProjectNames() []string { return append([]string(nil), p.projectNames...) }
func (p *ProjectInfo) FullName() string       { return p.fullName }

// Update creates a new ProjectInfo object with a new project added to the list.
func (p *ProjectInfo) Update(projectName string) *ProjectInfo {
	return NewProjectInfo(append([]string{projectName}, p.projectNames...))
}
