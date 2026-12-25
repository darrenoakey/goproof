module github.com/darrenoakey/goproof

go 1.23.0

require github.com/darrenoakey/goproof/solver v0.1.0-alpha.1

require github.com/go-air/gini v1.0.4 // indirect

retract (
	v0.1.1 // Retraction-only marker, not a supported release.
	v0.1.0 // Withdrawn JVM-backed verifier.
)
