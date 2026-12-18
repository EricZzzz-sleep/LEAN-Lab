import Mathlib

/-!
# OEIS A268642: Seelmann's sequence is a permutation

Seelmann's sequence starts with `a(1) = 1`. After that, `a(n + 1) = ⌈a(n) / 2⌉` unless this
value has already appeared, in which case `a(n + 1) = 3 a(n)`:
`1, 3, 2, 6, 18, 9, 5, 15, 8, 4, 12, 36, 108, 54, 27, …`

**Conjecture:** every positive integer appears exactly once.
OEIS mentions a claimed proof posted on Reddit that has not been checked.

Below, `seelmann n` is the term `a(n + 1)`, so indexing starts at `0`.

## References
* [OEIS A268642](https://oeis.org/A268642)
-/

namespace LeanLab.A268642

/-- The terms `a(n + 1), a(n), …, a(1)` of Seelmann's sequence, newest first. -/
def seelmannRev : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := seelmannRev n
    let x := l.headD 1
    (if (x + 1) / 2 ∈ l then 3 * x else (x + 1) / 2) :: l

/-- Seelmann's sequence, indexed from `0`: `seelmann n = a(n + 1)`. -/
def seelmann (n : ℕ) : ℕ :=
  (seelmannRev n).headD 1

/-! ### Sanity checks against the OEIS data -/

#guard (List.range 33).map seelmann ==
  [1, 3, 2, 6, 18, 9, 5, 15, 8, 4, 12, 36, 108, 54, 27, 14, 7, 21, 11, 33, 17, 51, 26, 13,
    39, 20, 10, 30, 90, 45, 23, 69, 35]

/-! ### Warm-up -/

/-- Every term is positive. -/
theorem seelmann_pos (n : ℕ) : 0 < seelmann n := by
  sorry

/-! ### The conjecture (open) -/

/-- **Conjecture** (part 1): no value is repeated. -/
theorem seelmann_injective : Function.Injective seelmann := by
  sorry

/-- **Conjecture** (part 2): every positive integer appears. -/
theorem seelmann_surjective (m : ℕ) (hm : 0 < m) : ∃ n, seelmann n = m := by
  sorry

end LeanLab.A268642
