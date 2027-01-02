/*
 * This file is part of Kiama.
 *
 * Copyright (C) 2015-2019 Anthony M Sloane, Macquarie University.
 *
 * This Source Code Form is subject to the terms of the Mozilla Public
 * License, v. 2.0. If a copy of the MPL was not distributed with this
 * file, You can obtain one at http://mozilla.org/MPL/2.0/.
 */

// Source: Kiama 2.3.0 util/Filenames.scala.
package sourcebase

import (
	"fmt"
	"os"
	"strings"
	"time"
)

func DropPrefix(filename, prefix string) string {
	if !strings.HasPrefix(filename, prefix) {
		return filename
	}
	i := len(prefix)
	if i == 0 || (i == 1 && filename[0] == os.PathSeparator) {
		return filename
	}
	if i < len(filename) {
		if filename[i] == os.PathSeparator {
			i++
		}
		return filename[i:]
	}
	return ""
}
func DropCurrentPath(filename string) string { return DropPrefix(filename, CWD()) }
func DropDirectory(filename string) string {
	if i := strings.LastIndexByte(filename, os.PathSeparator); i >= 0 {
		return filename[i+1:]
	}
	return filename
}
func MakeTempFilename(suffix string) string {
	return fmt.Sprintf("%s%ckiama%d%s", os.TempDir(), os.PathSeparator, time.Now().UnixMilli(), suffix)
}
func ReplaceExtension(filename, newext string) string {
	if i := strings.LastIndexByte(filename, '.'); i >= 0 {
		filename = filename[:i]
	}
	return filename + newext
}
func CWD() string {
	cwd, err := os.Getwd()
	if err != nil {
		panic(err)
	}
	return cwd
}
