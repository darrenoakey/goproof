package front

import (
	"bytes"
	"go/scanner"
	"go/token"
	"strings"
)

// feToken is one token of Gobra's lexer. kind is the text of an operator or a
// keyword, "name" for an identifier, "int", "float", "imaginary", "rune" or
// "string" for a literal, ";" for a separator and "" at the end of the file.
type feToken struct {
	kind string
	lit  string // for ";", "\n" if the separator was inserted
	off  int
	end  int
}

// feKeywords are the words that GobraLexer.g4 adds to Go. The value says whether
// a line break after the word ends the statement (mode NLSEMI there).
var feKeywords = map[string]bool{
	"true": true, "false": true, "nil": true, "assert": false, "refute": false, "assume": false, "inhale": false, "exhale": false,
	"contra": false, "by": false, "requires": false, "preserves": false, "ensures": false, "invariant": false, "decreases": true,
	"pure": true, "implements": false, "as": false, "old": true, "before": true, "forall": false, "exists": false, "acc": true,
	"fold": false, "unfold": false, "unfolding": false, "asserting": false, "let": false, "in": false, "ghost": false, "elem": false,
	"subset": false, "union": false, "intersection": false, "setminus": false, "apply": false, "seq": true, "set": true, "mset": true,
	"dict": true, "option": true, "gpointer": true, "len": true, "new": true, "make": true, "cap": true, "some": true, "get": true,
	"domain": true, "axiom": true, "adt": true, "match": true, "none": true, "pred": false, "typeOf": true, "isComparable": true,
	"low": true, "lowContext": true, "share": false, "shared": false, "exclusive": false, "predicate": false, "writePerm": true,
	"noPerm": true, "trusted": true, "outline": false, "dup": false, "pkgInvariant": false, "openDupPkgInv": true,
	"importRequires": false, "proof": false, "with": false, "opaque": true, "mayInit": true, "atomic": true, "reveal": false,
	"critical": false, "opensInvariants": true, "friendPkg": false, "rel": false,
}

// feLex reads a file with Go's scanner and corrects the places where Gobra's
// lexer differs: its words, its operators and the range "..", which Go would
// read as the end of one number and the start of another. digit is the first digit that
// a number cannot have, as in 0b2: a syntax error, but not always the first of the file.
func feLex(tf *token.File, src []byte) (out []feToken, digit *feReject, err error) {
	at := func(off int) token.Position { return tf.PositionFor(tf.Pos(off), false) }
	if bytes.HasPrefix(src, []byte("\uFEFF")) {
		return nil, nil, unsupported(at(0), "UTF-8 byte order mark is unsupported")
	}
	for i, b := range src {
		if b == '\r' && (i+1 == len(src) || src[i+1] != '\n') {
			return nil, nil, unsupported(at(i), "only LF and CRLF line endings are supported")
		}
	}
	base := 0
	add := func(kind, lit string, off, size int) {
		out = append(out, feToken{kind, lit, off, off + size})
	}
	joined := func(kind string, off int) bool { // the token before off is kind and touches it
		return len(out) > 0 && out[len(out)-1].kind == kind && out[len(out)-1].end == off
	}
	replace := func(kind string, end int) {
		out[len(out)-1].kind, out[len(out)-1].end = kind, end
	}
restart:
	for {
		part := src[base:]
		sub := token.NewFileSet().AddFile(tf.Name(), -1, len(part))
		var s scanner.Scanner
		s.Init(sub, part, func(p token.Position, message string) {
			if o := base + p.Offset; o < len(src) && strings.IndexByte("?@#", src[o]) >= 0 && strings.HasPrefix(message, "illegal character") {
				return
			}
			if off := min(base+p.Offset, len(src)); err != nil {
				return
			} else if strings.HasPrefix(message, "invalid digit") && !bytes.Contains(src, []byte("#backend")) {
				// Gobra's lexer ends the number before the digit, and no rule has two
				// numbers side by side, see numbers.
				if digit == nil {
					digit = &feReject{tf.Pos(off), message}
				}
			} else {
				err = unsupported(at(off), "%s", message)
			}
		}, 0)
		for {
			pos, tok, lit := s.Scan()
			off := base + sub.Offset(pos)
			// A range such as [1..3] or [a..b].
			dots := -1
			if tok == token.FLOAT && strings.HasSuffix(lit, ".") && off+len(lit) < len(src) && src[off+len(lit)] == '.' {
				dots = off + len(lit) - 1
			} else if tok == token.PERIOD && bytes.HasPrefix(src[off:], []byte("..")) && !bytes.HasPrefix(src[off:], []byte("...")) {
				dots = off
			}
			if dots >= 0 {
				if err != nil {
					return nil, nil, err
				}
				if dots > off {
					add("int", string(src[off:dots]), off, dots-off)
				}
				add("..", "", dots, 2)
				base = dots + 2
				continue restart
			}
			if err != nil {
				return nil, nil, err
			}
			switch {
			case tok == token.EOF:
				add("", "", len(src), 0)
				return out, digit, nil
			case tok == token.SEMICOLON:
				if lit == "\n" && len(out) > 0 {
					last := out[len(out)-1]
					if ends, word := feKeywords[last.kind]; word && !ends || last.kind == "?" || last.kind == "#" {
						continue
					}
					add(";", "\n", min(off, len(src)), 0)
					continue
				}
				add(";", lit, off, 1)
			case tok == token.IDENT:
				if joined("#", off) && (lit == "lhs" || lit == "backend") {
					replace("#"+lit, off+len(lit))
				} else if _, word := feKeywords[lit]; word {
					add(lit, lit, off, len(lit))
				} else {
					add("name", lit, off, len(lit))
				}
			case tok == token.INT || tok == token.FLOAT || tok == token.IMAG || tok == token.CHAR || tok == token.STRING:
				kind := map[token.Token]string{token.INT: "int", token.FLOAT: "float", token.IMAG: "imaginary", token.CHAR: "rune", token.STRING: "string"}[tok]
				add(kind, lit, off, len(lit))
			case tok == token.ILLEGAL:
				if len(lit) != 1 || strings.IndexByte("?@#", lit[0]) < 0 {
					return nil, nil, unsupported(at(off), "illegal character")
				}
				add(lit, "", off, 1)
			case tok == token.GTR && joined("==", off):
				replace("==>", off+1)
			case tok == token.ASSIGN && joined("==", off):
				replace("===", off+1)
			case tok == token.ASSIGN && joined("!=", off):
				replace("!==", off+1)
			case tok == token.MUL && joined("--", off):
				replace("--*", off+1)
			case tok == token.OR && joined(":", off):
				replace(":|", off+1)
			default:
				text := tok.String()
				add(text, text, off, len(text))
			}
		}
	}
}
