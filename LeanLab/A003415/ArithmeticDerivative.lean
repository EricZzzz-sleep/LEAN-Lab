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
  rw [arithDeriv, Nat.primeFactorsList_prime hp]
  simp [Nat.div_self hp.pos]

/-- The Leibniz rule `(m n)' = m' n + m n'`. -/
theorem arithDeriv_mul (m n : ℕ) :
    arithDeriv (m * n) = arithDeriv m * n + m * arithDeriv n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [arithDeriv]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [arithDeriv]
  unfold arithDeriv
  rw [((Nat.perm_primeFactorsList_mul hm.ne' hn.ne').map _).sum_eq, List.map_append,
    List.sum_append]
  have h1 : (m.primeFactorsList.map fun p ↦ m * n / p) =
      m.primeFactorsList.map fun p ↦ m / p * n :=
    List.map_congr_left fun p hp ↦
      Nat.mul_div_right_comm (Nat.dvd_of_mem_primeFactorsList hp) n
  have h2 : (n.primeFactorsList.map fun p ↦ m * n / p) =
      n.primeFactorsList.map fun p ↦ m * (n / p) :=
    List.map_congr_left fun p hp ↦
      Nat.mul_div_assoc m (Nat.dvd_of_mem_primeFactorsList hp)
  rw [h1, h2, List.sum_map_mul_right, List.sum_map_mul_left]

theorem arithDeriv_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    arithDeriv (p ^ k) = k * p ^ (k - 1) := by
  rw [arithDeriv, hp.primeFactorsList_pow, List.map_replicate, List.sum_replicate, smul_eq_mul]
  rcases k with _ | k
  · simp
  · rw [pow_succ, Nat.mul_div_cancel _ hp.pos, Nat.add_sub_cancel]

/-- `(p ^ p)' = p ^ p` for every prime `p`. -/
theorem arithDeriv_prime_pow_self {p : ℕ} (hp : p.Prime) : arithDeriv (p ^ p) = p ^ p := by
  rw [arithDeriv_prime_pow hp, ← pow_succ', Nat.sub_add_cancel hp.one_lt.le]


theorem le_one_of_arithDeriv_eq_zero {m : ℕ} (h : arithDeriv m = 0) : m ≤ 1 := by
  by_contra hm
  have hq : m.minFac ∈ m.primeFactorsList :=
    (Nat.mem_primeFactorsList (by omega)).2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m⟩
  have h1 : m / m.minFac ≤ arithDeriv m :=
    List.le_sum_of_mem (List.mem_map_of_mem hq)
  have h2 : 0 < m / m.minFac :=
    Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos m)
  omega

/-- The fixed points of the arithmetic derivative are `0` and `p ^ p` with `p` prime. -/
theorem arithDeriv_eq_self_iff (n : ℕ) :
    arithDeriv n = n ↔ n = 0 ∨ ∃ p, p.Prime ∧ n = p ^ p := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · exact Or.inl h0
    right
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp [arithDeriv] at h
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    obtain ⟨a, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have ha : 0 < a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact absurd (by simpa using hpn) hpm
      · exact ha
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    rw [arithDeriv_mul, arithDeriv_prime_pow hp] at h
    have hpow : p ^ a = p ^ (a - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    have h' : a * m + p * arithDeriv m = p * m := by
      refine Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (a - 1)) ?_
      rw [hpow] at h
      linarith
    have hpa : p ∣ a * m :=
      (Nat.dvd_add_left (dvd_mul_right p _)).mp (h' ▸ dvd_mul_right p m)
    have hap : p ≤ a := Nat.le_of_dvd ha ((hp.dvd_mul.mp hpa).resolve_right hpm)
    have hpm' : p * m ≤ a * m := Nat.mul_le_mul_right m hap
    have hm' : arithDeriv m = 0 :=
      (Nat.mul_eq_zero.mp (by omega : p * arithDeriv m = 0)).resolve_left hp.ne_zero
    have hap' : a = p := Nat.eq_of_mul_eq_mul_right hm (by omega)
    have hm1 : m = 1 := by
      have := le_one_of_arithDeriv_eq_zero hm'
      omega
    exact ⟨p, hp, by rw [hap', hm1, mul_one]⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · simp [arithDeriv]
    · exact arithDeriv_prime_pow_self hp

/-! ### The conjecture (open) -/

/-- **Conjecture** (Ufnarovski–Åhlander): every periodic point of the arithmetic derivative
is a fixed point. -/
theorem no_nontrivial_cycles (n k : ℕ) (hk : 0 < k) (h : arithDeriv^[k] n = n) :
    arithDeriv n = n := by
  sorry

end LeanLab.A003415
