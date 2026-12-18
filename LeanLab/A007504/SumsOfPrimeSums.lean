import Mathlib

/-!
# OEIS A007504: representations by sums of the first `n` primes

Let `S(m)` be the sum of the first `m` primes: `S(1) = 2, S(2) = 5, S(3) = 10, …`

**Conjecture** (Zhi-Wei Sun): every integer `n ≥ 5340` can be written as
`S(i) + S(j) + 2 S(k)` with `i, j, k > 0`. It has been checked for all `n ≤ 10⁹`.

## References
* [OEIS A007504](https://oeis.org/A007504), comment by Zhi-Wei Sun (Oct 09 2025).
-/

namespace LeanLab.A007504

/-- The sum of the first `m` primes. -/
noncomputable def primeSum (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, Nat.nth Nat.Prime i

/-! ### The conjecture (open) -/

/-- **Conjecture** (Zhi-Wei Sun): every `n ≥ 5340` is `S(i) + S(j) + 2 S(k)` with
`i, j, k > 0`. -/
theorem sun_conjecture (n : ℕ) (hn : 5340 ≤ n) :
    ∃ i j k, 0 < i ∧ 0 < j ∧ 0 < k ∧ n = primeSum i + primeSum j + 2 * primeSum k := by
  sorry

end LeanLab.A007504
