// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/utility/Helpers.scala

package server

import (
	"os"
	"syscall"

	"gobra-direct/viper/rt"
)

// The object Helpers and getArgListFromArgString are declared in utility_helpers_arg_string.go.

func (*HelpersT) CanonizedFile(some_file_path string) *rt.Path {
	f := rt.NewPath(some_file_path)
	if f.IsAbsolute() {
		return f
	} else {
		userDir, err := os.Getwd()
		if err != nil {
			panic(rt.NewIOException(err.Error()))
		}
		return rt.NewPath(userDir, some_file_path)
	}
}

// fileCanWrite is java.io.File.canWrite.
func fileCanWrite(f *rt.Path) bool {
	const writeAccess = 2 // W_OK
	return syscall.Access(f.String(), writeAccess) == nil
}

func (h *HelpersT) ValidatePath(path string) bool {
	f := h.CanonizedFile(path)
	return (f.IsFile() || f.IsDirectory()) && fileCanWrite(f) || fileCanWrite(f.GetParent())
}

func (h *HelpersT) ValidateViperFile(path string) bool {
	f := h.CanonizedFile(path)
	return f.IsFile() && fileCanWrite(f)
}
