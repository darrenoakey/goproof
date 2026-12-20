# Checked subexpressions of raw heap and fixed arrays

The unchanged Gobra v26.09 `subexpression_overflow.gobra` can be checked as
one raw package with both scalar and heap definitions. The native checked
mode now admits by-value scalar array parameters of length 1–8, with one
independent input binding for each cell and Go-validated, fixed constant
index reads. It also admits unnamed cell-integer returns from the checked
heap fragment. It checks the dereference itself and the surrounding
arithmetic independently, preserving expression positions.

The exact reference expects overflow on lines 12, 19, 27 and 41. The native
runner establishes those four negative results and proves the other two
original functions (`pointerDerefNonOverflow`, `head`). Independent tests
replay signed array sums outside `int8`, check a 32-bit pointer witness at
`2147483647`, and reject dynamic or out-of-range indexing, writes, slices,
and oversized arrays. No compiler checks or unsupported forms are skipped.
The bound restricts accepted program shapes, not the values in any cell.

This does not cover aggregate methods, arrays as shared pointer cells,
array mutation or symbolic indices. The original `overflow_int32.gobra`
remains unsupported and is not substituted with these controls.
