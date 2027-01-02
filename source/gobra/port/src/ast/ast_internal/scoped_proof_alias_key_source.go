// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Desugar.scala:3516,3578; Program.scala:51,72. Scala2.13.18 Tuple3
// constructor product. Dormant typed alias key; no lookup activation.
package internal

import (
	"gobra-direct/util"
	"unicode/utf8"
)

// Scala Tuple3 freshly constructed at the alias assignment. Keep actual
// internal Type and InterfaceT products (not names/printed types).
type ScopedSourceProofAliasKey struct {
	impl Type
	itf  *InterfaceT
	name string
}

func ScopedSourceProofAliasKeyHash(k *ScopedSourceProofAliasKey) (uint32, bool) {
	if k == nil {
		return 0, false
	}
	a, ok := ScopedSourceInternalTypeHash(k.impl)
	if !ok {
		return 0, false
	}
	b, ok := ScopedSourceInternalTypeHash(k.itf)
	if !ok {
		return 0, false
	}
	c, ok := util.ScalaUTF16StringHash(k.name)
	if !ok {
		return 0, false
	}
	return util.ScalaCaseClassValueHash("Tuple3", a, b, c)
}
func ScopedSourceProofAliasKeyEqual(a, b *ScopedSourceProofAliasKey) (bool, bool) {
	if a == nil || b == nil {
		return false, false
	}
	if a == b {
		return true, true
	}
	eq, known := ScopedSourceInternalTypeEqual(a.impl, b.impl)
	if !known || !eq {
		return eq, known
	}
	eq, known = ScopedSourceInternalTypeEqual(a.itf, b.itf)
	if !known || !eq {
		return eq, known
	}
	if !utf8.ValidString(a.name) || !utf8.ValidString(b.name) {
		return false, false
	}
	return a.name == b.name, true
}
func NewScopedSourceProofAliasKey(impl Type, itf *InterfaceT, name string) *ScopedSourceProofAliasKey {
	return &ScopedSourceProofAliasKey{impl: impl, itf: itf, name: name}
}
func ScopedSourceProofAliasKeySame(a, b *ScopedSourceProofAliasKey) (bool, bool) {
	return a == b, a != nil && b != nil
}
func (k *ScopedSourceProofAliasKey) Impl() Type       { return k.impl }
func (k *ScopedSourceProofAliasKey) Itf() *InterfaceT { return k.itf }
func (k *ScopedSourceProofAliasKey) Name() string     { return k.name }
