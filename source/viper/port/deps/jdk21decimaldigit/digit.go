// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// The digit ranges are numerical UnicodeData facts from
// OpenJDK21 890adb6410d,
// UnicodeData.txt SHA256 806e9aed65037197f1ec85e12be6e8cd870fc5608b4de0fffd990f689f376a73.
// Independently written lookup over numerical UnicodeData facts; not
// a translation of OpenJDK CharacterData implementation.
package jdk21decimaldigit

// Character.digit(char,10), precisely BMP Nd values. Surrogates are not
// decimal digits; supplementary digits are two UTF-16 chars and rejected.
func Digit(c uint16)int32{
    for _,zero:=range [...]uint16{
        0x0030,0x0660,0x06f0,0x07c0,0x0966,0x09e6,0x0a66,
        0x0ae6,0x0b66,0x0be6,0x0c66,0x0ce6,0x0d66,0x0de6,
        0x0e50,0x0ed0,0x0f20,0x1040,0x1090,0x17e0,0x1810,
        0x1946,0x19d0,0x1a80,0x1a90,0x1b50,0x1bb0,0x1c40,
        0x1c50,0xa620,0xa8d0,0xa900,0xa9d0,0xa9f0,0xaa50,
        0xabf0,0xff10,
    }{
        if c>=zero&&c<=zero+9{return int32(c-zero)}
    }
    return -1
}

