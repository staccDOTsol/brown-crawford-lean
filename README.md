> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# Brown and Crawford's Five Families Around a Well (Lean 4.37.1)

Standalone, zero-import Lean `4.37.1` formalization targeting `google-deepmind/formal-conjectures#12827` (Brown and Crawford's *Five Families Around a Well*: derangement-factorial GCD problem).

Author: [@staccoverflow](https://x.com/staccoverflow)

## Contents

- `BrownCrawford.lean` (`158` lines, `6,487` bytes, SHA256 `a3263cd289d4cb232467b17687a0949278a5a3b94852f2837c7179390e276f2e`)
  - Zero imports (no Mathlib, no Std)
  - Zero `sorry`, zero `native_decide`, zero errors, zero warnings under `-DautoImplicit=false`

## Proved Theorems

1. `BrownCrawford.derange_rec_signed`: For all `m : Nat`,
   `(derange (m + 1) : Int) = ((m + 1 : Nat) : Int) * (derange m : Int) + altSign (m + 1)`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
2. `BrownCrawford.dvd_facShift_gt`: Every divisor `d > 1` of `facShift m` (`m! + (-1)^m`) satisfies `m < d`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
3. `BrownCrawford.gcd_factor_gt`: Every divisor `d > 1` of `Nat.gcd (derange m) (facShift m)` satisfies `m < d`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.
4. `BrownCrawford.witness_m9`: `derange 9 = 133496`, `facShift 9 = 362879`, and `Nat.gcd (derange 9) (facShift 9) = 11`.
   Axioms: none (`0` axioms).
5. `BrownCrawford.checkRange2To25_ok`: `checkRange2To25 = true`.
   Axioms: none (`0` axioms).
6. `BrownCrawford.unique_hit_2_to_25`: For all `2 <= m <= 25`,
   `1 < Nat.gcd (derange m) (facShift m) <-> m = 9`.
   Axioms: `[propext, Classical.choice, Quot.sound]`.

Helper theorems `BrownCrawford.fac_pos` and `BrownCrawford.dvd_fac_of_le` also depend only on `[propext, Classical.choice, Quot.sound]`.

## Docstring Notes

The `.lean` file is kept byte-for-byte identical to the audited build. Two minor comment-only notes:

- In `BrownCrawford.lean` lines 25 and 131, the comment mentions `0` axioms next to `unique_hit_2_to_25`; it is `checkRange2To25_ok` that depends on `0` axioms, while `unique_hit_2_to_25` depends on `[propext, Classical.choice, Quot.sound]`.
- In `BrownCrawford.lean` line 117, the comment writes `gcd_prime_factor_gt`; the theorem name at line 119 is `gcd_factor_gt`.

## Honest Scope

This formalization proves the exact signed derangement recurrence, the strict lower bound `m < d` on every divisor `d > 1` of `gcd(D_m, m! + (-1)^m)`, the exact `m = 9` witness (`gcd = 11`), and kernel-verified uniqueness for `2 <= m <= 25`. An offline Python sweep confirmed no second hit for `2 <= m <= 2,000`. Whether `m = 9` is unique for all `m >= 2` remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false BrownCrawford.lean
shasum -a 256 -c SHA256SUMS.txt
```
