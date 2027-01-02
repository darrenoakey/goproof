# Gobra Go-target parser substrate

Upstream source: Gobra `baa53cceb32035d0edf36bad9f132a92a16d8d06`.
The four files under `grammar/` correspond directly to
`src/main/antlr4/`. Only Java semantic-action references and the
per-parser `specOnly` declaration were translated to Go. Rule structure,
token definitions, order, lookahead offsets and predicate conditions
were retained. The upstream checkout and tests were not edited.

`gobra_parser_base.go` is the translation of upstream
`src/main/java/viper/gobra/frontend/GobraParserBase.java`; its existing
notice accompanies it in `PARSER_BASE_LICENSE`. The grammar notices and
root MPL license are preserved.

Generator: Maven Central org.antlr:antlr4:4.13.1 complete artifact,
with its published SHA-1 verified before use. SHA-256:
`bc13a9c57a8dd7d5196888211e5ede657cb64a3ce968608697e4f668251a8487`.
The original project pins that generator version in `genparser.sh`.
From the grammar directory the generator argument sequences were:
`-Dlanguage=Go -package gobraantlr -no-listener -visitor -o generated GobraLexer.g4`
and
`-Dlanguage=Go -package gobraantlr -no-listener -visitor -o generated -lib generated GobraParser.g4`.
Only the Go parser, lexer and visitor files are required at runtime,
with the pure-Go `github.com/antlr4-go/antlr/v4 v4.13.1` dependency.
Neither the generator jar nor a JVM is needed to build or run the
checked-in Go sources.

The generated sources passed gofmt. Generator emitted the original
grammar warnings about an empty-match lexer rule and options in the
imported parser grammar; no generator error occurred. The package
compile and unmodified upstream suite were not run in this pass.

## Host-type delta and checked-in parser hashes

The checked-in `grammar/GobraParser.g4` is a Go-target derivative of the
upstream `src/main/antlr4/GobraParser.g4` (`ba1c2743791ec71fe428d37582b8e09dd4688b65e5df9470bad8ec0f0a8037ae`):
the grammar rules, alternatives, options and predicates are unchanged; only the
host-language type names in five declarations carry the Go form (`bool`, where
upstream writes `boolean`): `outlineStatement`, `specification` (returns),
`functionDecl`, `methodDecl`, `closureDecl`, 16 uses in total. Upstream is
untouched. With the Java names the recorded `-Dlanguage=Go` procedure emits
undefined `boolean` identifiers; the checked-in generated parser
`gobra_parser.go` was corrected to `bool` by hand at check-in time
(95 `bool`, 0 `boolean`). The derivative now matches what the checked-in parser
already does, so re-running the recorded procedure reproduces host types
without a manual step. This equivalence is a prediction from source, not an
executed regeneration.

Derivative, before the host-type fix:
`257876f21f479b696e20beb843b637a60eecb8cac386b8a4b59b5d4968183252`; after:
`8cd26f8e75c6f1646175d21f220752e456fa9f824c7562f28c4b167917a82892`.
Checked-in generated `gobra_parser.go` (hand-corrected, normalized):
`afcd68a5ffd87df58eecd802b48d570df1e3c647f15cc51655c01b40c232f76b`.
No raw generator output is checked in; the pre-correction raw output is not
retained, so raw and normalized are not both available as files.
