// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/util/OutputUtil.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package util

// PostfixFile translates postfixFile(f: Path, postfix: String): Path for the default Unix file
// system: f and the result are normalized as java.nio.file.Path does on construction (repeated and
// trailing separators are removed, dot segments are kept). An invalid path panics, where Scala
// throws an InvalidPathException. PostfixFileWithProvider covers other Path implementations.
func PostfixFile(f, postfix string) string {
	path, err := NewOutputUnixUTF8Path(f)
	if err != nil {
		panic(err)
	}
	result, err := PostfixFileWithProvider[OutputUnixUTF8Path](path, &postfix)
	if err != nil {
		panic(err)
	}
	return result.String()
}
