// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/reporting/LogbackOutputHighlighter.scala.
package reporting

// LogbackOutputHighlighter selects the foreground color for a logging event.
type LogbackOutputHighlighter struct{}

type LogbackHighlighterLevel interface {
	ToInt() int32
}

type LogbackHighlighterEvent interface {
	GetLevel() LogbackHighlighterLevel
}

func (LogbackOutputHighlighter) GetForegroundColorCode(event LogbackHighlighterEvent) string {
	level := event.GetLevel()
	switch level.ToInt() {
	case 40000: // Level.ERROR_INT
		return "1;" + "31" // BOLD + RED_FG
	case 30000: // Level.WARN_INT
		return "33" // YELLOW_FG
	case 20000: // Level.INFO_INT
		return "36" // CYAN_FG
	default:
		return "39" // DEFAULT_FG
	}
}
