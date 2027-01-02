// Source: Java SE 21 Double.toString(double), decimal selection and formatting.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 pins OpenJDK 21.
package frontend

import ast "gobra-direct/ast/frontend"

// Use the exact shared JDK 21 display and decimal-selection law. The AST
// owner also uses it for retained hexadecimal provenance; no divergent
// Go projection and no second rational implementation.
func jdk21DoubleString(value float64) string {
    return ast.ParsedHexFloatDisplay(value)
}
