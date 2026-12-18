import Mathlib

/-!
# OEIS A006093: sums of `1 / (p - 1)` over consecutive primes are distinct

Let `p₁ = 2, p₂ = 3, p₃ = 5, …` be the primes. For `s ≤ t`, consider the sum
`1 / (pₛ - 1) + 1 / (pₛ₊₁ - 1) + ⋯ + 1 / (pₜ - 1)`.

**Conjecture** (Zhi-Wei Sun): all these sums are pairwise distinct.

Below, primes are indexed from `0` via `Nat.nth Nat.Prime`, so `Nat.nth Nat.Prime 0 = 2`.

## References
* [OEIS A006093](https://oeis.org/A006093), comment by Zhi-Wei Sun.
-/

namespace LeanLab.A006093

/-- `∑_{k = s}^{t} 1 / (p_k - 1)`, with primes indexed from `0`. -/
noncomputable def recipSum (s t : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc s t, 1 / ((Nat.nth Nat.Prime k : ℚ) - 1)

/-! ### The conjecture (open) -/

/-- **Conjecture** (Zhi-Wei Sun): two such sums are equal only for the same range. -/
theorem recipSum_eq_iff {i j s t : ℕ} (hij : i ≤ j) (hst : s ≤ t)
    (h : recipSum i j = recipSum s t) : i = s ∧ j = t := by
  sorry

end LeanLab.A006093
