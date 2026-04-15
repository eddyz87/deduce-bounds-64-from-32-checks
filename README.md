# CBMC tests for deduce_bounds_64_from_32

Formal verification of `deduce_bounds_64_from_32()` from `kernel/bpf/verifier.c`
using [CBMC](https://www.cprover.org/cbmc/).

`main.c` contains a self-contained extract of:
- `u64_tighten_umin`, `u64_tighten_umax`, `deduce_bounds_64_from_32`
- A stripped-down `struct bpf_reg_state` (only range fields)

## Properties checked

**check_soundness** -- for any register state and any value `v` that
satisfies all bounds (u64, s64, u32, s32), after tightening `v` must
still satisfy all bounds. In other words, tightening never excludes a
valid value.

**check_invalid_preserved** -- if no value satisfies all bounds
simultaneously (the ranges are contradictory), then after tightening
no value satisfies all bounds either. In other words, tightening never
turns an inconsistent state into a consistent one.

## Usage

    make                  # run both checks
    make check-soundness  # run soundness only
    make check-invalid    # run invalidity preservation only

Requires `cbmc` in PATH.
