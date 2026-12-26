# Third-party notices

GoProof is licensed under [Apache-2.0](LICENSE). The native prerelease uses the
separately importable GoProof Solver and its MIT-licensed, pinned Gini
implementation. See [solver/NOTICE](solver/NOTICE) and the
[Gini license](solver/licenses/gini.txt).

The native port uses Gobra v26.09 as its language reference (Viper project,
ETH Zurich, commit `d2c5af5450540c502855e53f4a5af1ba7630c41f`). The Gobra
source is MPL-2.0 with exceptions documented in the
[pinned upstream license](docs/licenses/Gobra-v26.09.txt). The listed
regression resources used by native tests are CC0. No Gobra, Java or Z3
binaries are bundled with or invoked by the native prerelease. The removed
prototype and its original notices remain in Git history.

GoProof is independent and is not endorsed by the upstream projects.
