// Port of src/main/java/viper/gobra/frontend/GobraParserBase.java,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Imported to Gobra from https://github.com/antlr/grammars-v4/blob/4c06ad8cc8130931c75ca0b17cbc1453f3830cd2/golang
// See PARSER_BASE_LICENSE.

package gobraantlr

import "github.com/antlr4-go/antlr/v4"

// GobraParserBase is the host implementation of the imported grammar predicates.
type GobraParserBase struct {
	*antlr.BaseParser
}

// closingBracket reports whether the next token is a closing brace or parenthesis.
func (p *GobraParserBase) closingBracket() bool {
	stream := p.GetTokenStream()
	prevTokenType := stream.LA(1)
	return prevTokenType == GobraParserR_CURLY || prevTokenType == GobraParserR_PAREN
}

// isSpecKeyword reports whether the next token is the contextual "spec" keyword.
func (p *GobraParserBase) isSpecKeyword() bool {
	token := p.GetTokenStream().LT(1)
	return token.GetTokenType() == GobraParserIDENTIFIER && token.GetText() == "spec"
}
