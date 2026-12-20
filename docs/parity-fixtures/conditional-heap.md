# Conditional heap control and contracts

For annotated Go, bounded `if { ... } else { ... }` forks the current heap,
including its exact fractional permission counters and pending defer stack.
The two states keep complementary guards and never share mutable ownership.
An explicit return finishes only that path, and active defers run LIFO on its
own exit heap before postcondition checks. Alias classes are enumerated
before splitting; if two names designate one cell, their shares and stored
values refer to that same cell on each subsequent path.

Boolean heap postconditions accept Gobra `condition ? then : else`, including
right-associated or parenthesized nesting. The chosen arm is checked under
its guard. Logical arithmetic in that arm remains mathematical; range
checks or exact reasoning, not wrapping, preserve its interpretation.
Permissions can frame the conditional via unconditional `acc` conjuncts;
`acc` inside an arm, ternaries in requires, arbitrary ternary result types,
loop/initializer/else-if forms, effects in branched callees, and lexical code
after an explicit return are not accepted. Nested explicit blocks may express
supported else-if control. No permission is inferred from unmodeled syntax.

Independent tests (`internal/nativegobra/conditional_heap_test.go`) prove an
alias-only update with two half-shares and reject writing in the nonalias
case. An incorrect alias-only postcondition produces an alias witness.
Other tests cover conditional defer with the expected `6`/`5` final states,
the swapped postcondition, isolated permission loss, nested guards, both
exit types, and selected versus unselected mathematical expressions.

This does **not** enable raw pointer input. The original `defer-simple-01.gobra`
continues to be refused at `55:33` by the raw frontend. Its raw heap syntax,
mutable captured locals, and dead statements after a return are not modeled
by this tranche. The unchanged strict inventory should still report 18 of 25
matched, seven unsupported; none of the new controls are added to it.
