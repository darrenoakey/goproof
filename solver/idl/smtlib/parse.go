package smtlib

import (
	"bufio"
	"context"
	"fmt"
	"io"
	"strings"
)

const maxBytes = 1 << 20

type expression struct {
	atom string
	list []expression
}

type parser struct {
	buf   *bufio.Reader
	bytes int
}

func (p *parser) next() (byte, error) {
	if p.bytes >= maxBytes {
		return 0, fmt.Errorf("SMT input size limit")
	}
	c, err := p.buf.ReadByte()
	if err == nil {
		p.bytes++
	}
	return c, err
}

func (p *parser) lead(ctx context.Context) (byte, error) {
	comment := false
	for {
		if err := ctx.Err(); err != nil {
			return 0, err
		}
		b, err := p.next()
		if err != nil {
			return 0, err
		}
		if b == '\n' {
			comment = false
		}
		if comment || space(b) {
			continue
		}
		if b == ';' {
			comment = true
			continue
		}
		return b, nil
	}
}

func (p *parser) read(ctx context.Context, b byte, depth int) (expression, error) {
	if depth > 128 {
		return expression{}, fmt.Errorf("SMT expression nesting limit")
	}
	if b == ')' {
		return expression{}, fmt.Errorf("unexpected closing parenthesis")
	}
	if b != '(' {
		s, err := p.readAtom(b)
		return expression{atom: s}, err
	}
	out := expression{list: make([]expression, 0)}
	for {
		x, err := p.lead(ctx)
		if err == io.EOF {
			return expression{}, fmt.Errorf("unterminated SMT list")
		}
		if err != nil {
			return expression{}, err
		}
		if x == ')' {
			return out, nil
		}
		part, err := p.read(ctx, x, depth+1)
		if err != nil {
			return expression{}, err
		}
		out.list = append(out.list, part)
	}
}

func (p *parser) readAtom(b byte) (string, error) {
	var text strings.Builder
	for {
		if b < '!' || b > '~' || b == '"' || b == '|' {
			return "", fmt.Errorf("unsupported SMT token byte %q", b)
		}
		text.WriteByte(b)
		if text.Len() > 2048 {
			return "", fmt.Errorf("SMT token length limit")
		}
		peek, err := p.buf.Peek(1)
		if err == io.EOF {
			return text.String(), nil
		}
		if err != nil {
			return "", err
		}
		b = peek[0]
		if b == ')' || b == '(' || b == ';' || space(b) {
			return text.String(), nil
		}
		if _, err := p.next(); err != nil {
			return "", err
		}
	}
}

func space(b byte) bool { return b == ' ' || b == '\t' || b == '\n' || b == '\r' }
