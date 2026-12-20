# Requirements: request timeout

A service accepts a per-request timeout as a whole number of seconds from its
callers (an API field, a config file, a CLI flag). Any positive value is
accepted; there is no upper limit.

- **T1.** For every positive number of seconds, `Timeout` returns a positive
  `time.Duration`.
- **T2.** For every value a `time.Duration` can represent, the result is exactly
  that many seconds.
- **T3.** A larger request never yields a shorter timeout: values beyond what a
  `time.Duration` can hold (about 292 years) mean "effectively never" and
  saturate at the largest representable whole second.
