# Selected source annotation integer parsing

Source-only dormant candidate, modified 2026-12-31.

* `deps/scala21318parseint/parse_int.go`: Scala v2.13.18 StringParsers.scala,
  Apache-2.0, original header retained, exact LICENSE and NOTICE included.
  Source SHA256 12bcf6740350a55ef5c4b1654eda6f423b44c3f2a64d98549c16930a3f22ce79.
* `deps/jdk21parseint/parse_int.go`: OpenJDK jdk-21+35 commit
  890adb6410dab4606a4f26a942aed02fb2f55387 Integer.java, GPL-2.0-only
  WITH Classpath-exception-2.0, original header retained, exact LICENSE
  including exception provided. SHA256
  92a6457c0a88e90a2c6589f6be556639d7a1c32b24bc41f0c6e49ae70f79d6ea.
* `deps/jdk21decimaldigit/digit.go`: independently expressed finite
  table of BMP decimal-digit numerical facts, not copied CharacterData
  source; exact UnicodeData SHA256
  806e9aed65037197f1ec85e12be6e8cd870fc5608b4de0fffd990f689f376a73.
* The existing Silicon AnnotationInfo weight consumer remains MPL-2.0.
  The translated Scala and Java bodies are kept in separate packages,
  not represented as MPL-only code. Neither depends on the other's code.

No public distribution or legal clearance is asserted. The Classpath
exception applies to linking independent modules under its stated
conditions; confirm applicability to the translated dependency and
planned distribution, source-offer and notices, combined binary and
MPL/Apache obligations before publication. Do not infer that package
separation alone constitutes legal clearance. No runtime activation.
