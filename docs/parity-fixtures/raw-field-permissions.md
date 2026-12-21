# Raw record field permissions

The original `simple1.gobra` checks a fresh integer record initialized to 42,
access through its pointer, borrowing a half permission to its field in a
verified procedure, and preservation before and after that call. Native
verification operates on `(cell identity, field)` regions. Fractions cannot
move between distinct fields and aliased pointers spend from the same cell
budget. Call requirements, nil, and resources are checked before a
postcondition can be used. Returned shares cannot exceed those transferred.

Controls separately exercise missing permission, nil, alias double borrowing,
cross-field access, field paths in countermodels, and a full transfer whose
post-call field is unknown. The latter model is explicitly a summary witness,
not a concrete execution. Record-field operations in this increment use raw
mathematical integer mode and do not claim checked-method or complete heap
support. Loops, deferred record field calls and compound field writes remain
outside this slice.
