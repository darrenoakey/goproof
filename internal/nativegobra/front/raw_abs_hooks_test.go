package front

import "testing"

// Both hooks are connected. Interfaces must not be imported while absTypes numbers
// the heads of types for one feCheck: two numberings in one run contradict each
// other, and everything would follow from that.
func TestAbsInterfaceHooks(t *testing.T) {
	if feLowerings.Through == nil {
		t.Error("no lane prepares calls through interfaces")
	}
	if feLowerings.Several["assert type"] == nil {
		t.Error("no lane gives the values of v, ok := x.(T)")
	}
	if flowImportable["interface"] {
		t.Error("an interface may be imported, but the numbers of type heads are kept per package")
	}
}
