// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// ast/internal/PrettyPrinter.scala: DefaultPrettyPrinter line override and position tracking.
package sourcebase

import "strings"

// LineWithIndentPositionFix implements the internal Gobra printer's line(repl)
// override. Its scan advances by the replacement width plus current indentation;
// the generic Kiama LineWith deliberately advances only by replacement width.
func LineWithIndentPositionFix(repl Layout) Doc {
	return Doc{func(iw IW) DocStep {
		i, w := iw.Indent, iw.Width
		width := layoutLength(repl)
		outLine := func(h Horizontal) func(Out) Trampoline[Out] {
			return func(o Out) Trampoline[Out] {
				return Done[Out]{func(r Remaining) Trampoline[Buffer] {
					if h {
						return output(o, r-width, TextEntry{entryMarker{}, repl})
					}
					return output(o, w-i, TextEntry{entryMarker{}, "\n" + strings.Repeat(" ", max(0, i))})
				}}
			}
		}
		return func(c TreeCont) Trampoline[TreeCont] { return scan(width+i, outLine, c) }
	}}
}

// ObserveDocPosition runs a zero-width callback at the original traversal
// position; displayed columns and output offsets are different quantities.
func ObserveDocPosition(observe func(PPosition)) Doc {
	return Doc{func(iw IW) DocStep {
		return func(c TreeCont) Trampoline[TreeCont] {
			return EmptyDoc().Apply(iw)(func(p PPosition, dq Dq) Trampoline[Out] {
				observe(p)
				return c(p, dq)
			})
		}
	}}
}
