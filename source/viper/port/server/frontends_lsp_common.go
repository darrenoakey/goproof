// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/Common.scala

package server

import (
	"fmt"
	"net/url"
	"strings"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// CommonT, Common, IsIdentChar and IsIdentStartChar are declared in
// frontends_lsp_common_position_boundary.go.

// UriFromString is java.net.URI.create: a syntax error is an IllegalArgumentException.
// url.Parse accepts some characters which java.net.URI rejects everywhere, hence they are checked first.
func (*CommonT) UriFromString(uri string) *url.URL {
	component := "path"
	for i, c := range uri {
		if strings.ContainsRune(" \"<>\\^`{|}", c) {
			index := len(fileContentUTF16(uri[:i]))
			panic(rt.NewIllegalArgumentException(fmt.Sprintf("Illegal character in %s at index %d: %s", component, index, uri)))
		}
		if c == '#' {
			component = "fragment"
		} else if c == '?' && component == "path" {
			component = "query"
		}
	}
	res, err := url.Parse(uri)
	if err != nil {
		panic(rt.NewIllegalArgumentException(err.Error()))
	}
	return res
}

// UriToPath is java.nio.file.Paths.get(URI) for the default file system provider.
func (*CommonT) UriToPath(uri *url.URL) *rt.Path {
	if uri.Scheme == "" {
		panic(rt.NewIllegalArgumentException("Missing scheme"))
	}
	if !strings.EqualFold(uri.Scheme, "file") {
		panic(&rt.Throwable{Name: "java.nio.file.FileSystemNotFoundException", Msg: fmt.Sprintf("Provider \"%s\" not installed", uri.Scheme)})
	}
	if uri.Opaque != "" {
		panic(rt.NewIllegalArgumentException("URI is not hierarchical"))
	}
	if uri.Host != "" || uri.User != nil {
		panic(rt.NewIllegalArgumentException("URI has an authority component"))
	}
	if uri.Fragment != "" {
		panic(rt.NewIllegalArgumentException("URI has a fragment component"))
	}
	if uri.RawQuery != "" || uri.ForceQuery {
		panic(rt.NewIllegalArgumentException("URI has a query component"))
	}
	if uri.Path == "" {
		panic(rt.NewIllegalArgumentException("URI path component is empty"))
	}
	if strings.ContainsRune(uri.Path, 0) {
		panic(rt.NewIllegalArgumentException("Nul character not allowed"))
	}
	return rt.NewPath(uri.Path)
}

func (*CommonT) FilenameFromUri(uri string) string {
	return rt.NewPath(uri).GetFileName().String()
}

func (*CommonT) ToPosition(pos silver.Position) *LSPPosition {
	switch lc := pos.(type) {
	case silver.HasLineColumn:
		return &LSPPosition{Line: lc.Line() - 1, Character: lc.Column() - 1}
	case *silver.NoPositionT:
		return &LSPPosition{Line: 0, Character: 0}
	case *silver.VirtualPosition:
		return &LSPPosition{Line: 0, Character: 0}
	}
	panic(rt.NewMatchError(pos))
}

func (c *CommonT) ToRange(sp silver.AbstractSourcePosition) *LSPRange {
	start := c.ToPosition(sp.Start())
	end := start
	if e, ok := sp.End().Unpack(); ok {
		end = c.ToPosition(e)
	}
	return &LSPRange{Start: start, End: end}
}

func (c *CommonT) ToLocation(sp silver.AbstractSourcePosition) *LSPLocation {
	return &LSPLocation{URI: commonPathToUri(sp.File()), Range: c.ToRange(sp)}
}

// commonPathToUri is java.nio.file.Path.toUri().toString() on a Unix file system:
// the absolute path is percent-encoded and directories get a trailing slash.
func commonPathToUri(p *rt.Path) string {
	abs := p.ToAbsolutePath()
	path := abs.String()
	var sb strings.Builder
	sb.WriteString("file:///")
	for i := 1; i < len(path); i++ {
		ch := path[i]
		if ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z' || ch >= '0' && ch <= '9' ||
			strings.IndexByte("-_.!~*'():@&=+$,;/", ch) >= 0 {
			sb.WriteByte(ch)
		} else {
			fmt.Fprintf(&sb, "%%%02X", ch)
		}
	}
	res := sb.String()
	if !strings.HasSuffix(res, "/") && abs.IsDirectory() {
		res += "/"
	}
	return res
}

func (*CommonT) ComparePosition(a, b *LSPPosition) int {
	if a == nil && b == nil {
		return 0
	}
	if a != nil && b == nil {
		return -1
	}
	if a == nil && b != nil {
		return 1
	}
	if a.Line < b.Line || (a.Line == b.Line && a.Character < b.Character) {
		return -1
	} else if a.Line == b.Line && a.Character == b.Character {
		return 0
	} else {
		return 1
	}
}

func (*CommonT) IsGlobalRange(range_ *LSPRange) bool { return range_ == nil }

func (*CommonT) ContainsPosition(range_ *LSPRange, pos *LSPPosition) int {
	if Common.ComparePosition(pos, range_.Start) < 0 {
		return -1
	} else if Common.ComparePosition(range_.End, pos) < 0 {
		return 1
	}
	return 0
}

// CompareRange returns `-4` if `r1 < r2`, `4` if `r1 > r2`,
// `-3` if `r1 <= r2`, `3` if `r1 => r2`, `0` if they are equal
// `-2` if `r1` contains `r2` start, `2` if `r1` contains `r2` end
// `-1` if `r1` is contained in `r2`, `1` if `r2` is contained in `r1`
func (*CommonT) CompareRange(r1, r2 *LSPRange) int {
	endStart := Common.ComparePosition(r1.End, r2.Start)
	if endStart < 0 {
		return -4
	}
	if endStart == 0 {
		return -3
	}
	startEnd := Common.ComparePosition(r1.Start, r2.End)
	if startEnd > 0 {
		return 4
	}
	if startEnd == 0 {
		return 3
	}
	startStart := Common.ComparePosition(r1.Start, r2.Start)
	endEnd := Common.ComparePosition(r1.End, r2.End)
	if endEnd == 0 && startStart == 0 {
		return 0
	} else if endEnd <= 0 && startStart <= 0 {
		return -2
	} else if endEnd >= 0 && startStart >= 0 {
		return 2
	} else if endEnd <= 0 && startStart >= 0 {
		return -1
	} else if endEnd >= 0 && startStart <= 0 {
		return 1
	}
	panic(rt.NewNotImplementedError("an implementation is missing")) // unreachable
}

// CompareSemVer returns 0 if equal, 1 if v1 is bigger than v2, -1 otherwise
func (*CommonT) CompareSemVer(v1, v2 string) int {
	toParts := func(v string) []int {
		parts := []int{}
		for _, part := range rt.JavaSplit(v, ".") { // a literal separator and not a regex
			parts = append(parts, commonJavaParseInt(part))
		}
		return parts
	}
	v1Parts := toParts(v1)
	v2Parts := toParts(v2)
	for i := 0; i < max(len(v1Parts), len(v2Parts)); i++ {
		component1, component2 := 0, 0
		if i < len(v1Parts) {
			component1 = v1Parts[i]
		}
		if i < len(v2Parts) {
			component2 = v2Parts[i]
		}
		if component1 > component2 {
			return 1
		}
		if component1 < component2 {
			return -1
		}
	}
	return 0
}
