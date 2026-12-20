# GoProof development

The JVM `v0.1.0` snapshot is historical and must not be used as a fallback
for the all-Go verifier. The `solver/` module is versioned with `solver/`
tag prefixes and must be tested with `GOWORK=off CGO_ENABLED=0` both there
and from an independent module. At the same version the historical command
may still exist as archival source; don't use it to certify native results.
Never count an unsupported construct, an inconsistent precondition, or a
solver timeout as a native proof.
