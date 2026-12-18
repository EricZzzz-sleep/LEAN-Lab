import Mathlib

/-!
# OEIS A003415: cycles of the arithmetic derivative

The *arithmetic derivative* `n'` of a natural number is determined by
`0' = 1' = 0`, `p' = 1` for every prime `p`, and the Leibniz rule `(m n)' = m' n + m n'`.
Writing `n = p₁ p₂ ⋯ pᵣ` as a product of primes (with repetition), this gives
`n' = n / p₁ + n / p₂ + ⋯ + n / pᵣ`, which is how it is defined below.

**Conjecture** (Ufnarovski–Åhlander, Conjecture 3): the map `n ↦ n'` has no nontrivial cycles.
If iterating the derivative `k ≥ 1` times returns to `n`, then `n` is already a fixed point.
The fixed points are exactly `0` and `p ^ p` with `p` prime.

## References
* [OEIS A003415](https://oeis.org/A003415)
* V. Ufnarovski and B. Åhlander, *How to Differentiate a Number*,
  Journal of Integer Sequences 6 (2003), Article 03.3.4.
-/

namespace LeanLab.A003415

/-- The arithmetic derivative: the sum of `n / p` over the prime factors `p` of `n`,
counted with multiplicity. -/
def arithDeriv (n : ℕ) : ℕ :=
  (n.primeFactorsList.map fun p ↦ n / p).sum

/-! ### Sanity checks against the OEIS data -/

#guard (List.range 20).map arithDeriv ==
  [0, 0, 1, 1, 4, 1, 5, 1, 12, 6, 7, 1, 16, 1, 9, 8, 32, 1, 21, 1]
#guard arithDeriv 27 == 27
#guard arithDeriv 3125 == 3125

/-! ### Warm-up: basic properties -/

theorem arithDeriv_zero : arithDeriv 0 = 0 := by
  simp [arithDeriv]

theorem arithDeriv_one : arithDeriv 1 = 0 := by
  simp [arithDeriv]

/-- `p' = 1` for every prime `p`. -/
theorem arithDeriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  sorry

/-- The Leibniz rule `(m n)' = m' n + m n'`. -/
theorem arithDeriv_mul (m n : ℕ) :
    arithDeriv (m * n) = arithDeriv m * n + m * arithDeriv n := by
  sorry

/-- `(p ^ p)' = p ^ p` for every prime `p`. -/
theorem arithDeriv_prime_pow_self {p : ℕ} (hp : p.Prime) : arithDeriv (p ^ p) = p ^ p := by
  sorry

/-! ### Known: the fixed points -/

/-- The fixed points of the arithmetic derivative are `0` and `p ^ p` with `p` prime. -/
theorem arithDeriv_eq_self_iff (n : ℕ) :
    arithDeriv n = n ↔ n = 0 ∨ ∃ p, p.Prime ∧ n = p ^ p := by
  sorry

/-! ### The conjecture (open) -/

/-- **Conjecture** (Ufnarovski–Åhlander): every periodic point of the arithmetic derivative
is a fixed point. -/
theorem no_nontrivial_cycles (n k : ℕ) (hk : 0 < k) (h : arithDeriv^[k] n = n) :
    arithDeriv n = n := by
  sorry

end LeanLab.A003415
