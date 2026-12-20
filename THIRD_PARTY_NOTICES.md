# Third-party notices

GoProof itself is licensed under the [Apache License 2.0](LICENSE). It has no Go module dependencies outside the Go
standard library.

**GoProof does not redistribute any third-party software.** This repository and its release archives contain no
Gobra, Java or Z3 binaries. `goproof setup` downloads each component directly from its official upstream
distribution, onto your machine, under that component's own license:

| Component | License | Source | License copy after setup |
|---|---|---|---|
| [Gobra](https://github.com/viperproject/gobra) v26.09 (Viper project, ETH Zurich) | Mozilla Public License 2.0. Exceptions: `project/` and `src/test/resources/` are CC0; `src/main/resources/stubs/sync` and `src/main/resources/builtin/` are copyright The Go Authors under Go's BSD-style license | official image `ghcr.io/viperproject/gobra:v26.09`, source revision `d2c5af5450540c502855e53f4a5af1ba7630c41f` | `<pin set>/LICENSES/gobra-LICENSE.txt` (fetched from that revision and checksum-verified) |
| Libraries inside `gobra.jar` (for example Scala, Akka 2.6.10, Akka HTTP 10.2.1, Apache Commons, ANTLR, Viper/Silicon) | their own licenses. The Apache Commons LICENSE and NOTICE files are inside the jar under `META-INF/` | as packaged by the Gobra project | inside `gobra.jar` |
| [Eclipse Temurin](https://adoptium.net) JRE 21.0.13.1+2 | GPL-2.0 with the Classpath Exception (OpenJDK) | `github.com/adoptium/temurin21-binaries` | `<pin set>/jre/…/legal/` |
| [Z3](https://github.com/Z3Prover/z3) 4.16.0 (Microsoft Research) | MIT | `github.com/Z3Prover/z3` releases | `<pin set>/z3/…/LICENSE.txt` |

GoProof runs these tools as separate processes (`java -jar gobra.jar …`, with Z3 as an external solver) and does not
modify them. It applies its named-integer rewrite to a temporary copy of *your* Go source before Gobra reads it, not
to Gobra.

GoProof is an independent project. It is not affiliated with or endorsed by ETH Zurich, the Viper project, the
Eclipse Foundation, Adoptium or Microsoft.

## Artwork

`docs/assets/hero.jpg` and `docs/assets/social-card.png` were generated for this project with ChatGPT image
generation (the card adds the project name, set in the system font, over the generated image). They are provided
under this repository's license.

## Native preview additions

- The GoProof Solver module uses `github.com/go-air/gini` v1.0.4 under the
  MIT license. See [the solver notice](solver/NOTICE) and
  [full license](solver/licenses/gini.txt).
- `cmd/goproof-native/main_test.go` adapts ordinary scalar cases from
  `overflow_checks/overflow_int32.gobra` and `overflow_int64.gobra` in the
  Gobra v26.09 regression suite (commit
  `d2c5af5450540c502855e53f4a5af1ba7630c41f`). These resources are CC0 1.0 as
  recorded in the [exact upstream license](docs/licenses/Gobra-v26.09.txt).
  No Scala or foreign solver implementation is copied into the native preview.
