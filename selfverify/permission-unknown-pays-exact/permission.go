package guard

// PermissionPositive reports whether an amount of permission is more than
// none. sign is the sign of its exact part; some means it also has an unknown
// positive part, left by a wildcard. The record permission lane uses it to
// allow a read and to keep a value across a call.
//
// goproof:obligation GUARD-PERMISSION-POSITIVE
// @ requires true
// @ ensures some ==> positive
// @ ensures sign > 0 ==> positive
// @ ensures !some && sign <= 0 ==> !positive
func PermissionPositive(sign int, some bool) (positive bool) {
	positive = some || sign > 0
	return positive
}

// PermissionCovers reports whether a held amount satisfies one demand. spare
// is the sign of the exact held part minus the exact demanded part; positive
// is PermissionPositive of the held amount; wildcard means the demand is for
// any positive amount. An unknown held part never helps an exact demand.
//
// goproof:obligation GUARD-PERMISSION-COVERS
// @ requires true
// @ ensures wildcard && positive ==> covered
// @ ensures wildcard && !positive ==> !covered
// @ ensures !wildcard && spare >= 0 ==> covered
// @ ensures !wildcard && spare < 0 ==> !covered
func PermissionCovers(spare int, positive, wildcard bool) (covered bool) {
	covered = spare >= 0 || positive
	if wildcard {
		covered = positive
	}
	return covered
}
