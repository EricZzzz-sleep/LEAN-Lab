import LeanLab.A003415.TwoCycles
import LeanLab.A003415.SquarefreeCycles
import Mathlib.Data.ZMod.Basic

/-!
# Main Road A1 (2-Cycles / Conjecture 4): Congruence & Small-`ω(m)` Obstructions

This file formalizes new structural, modular, and reciprocal-sum obstructions for nontrivial
2-cycles `(n, m)` of `arithDeriv` (`arithDeriv n = m`, `arithDeriv m = n`, `n < m`):

* **Theorem 5.6 (`two_cycle_mod_four`):** Exact mod-4 laws for every 2-cycle:
  - Odd–Odd case: `m % 4 = ω(n) % 4` and `n % 4 = ω(m) % 4` (completely independent of which
    primes divide `n` or `m`).
  - Even-`m` case (`2 ∣ m`): `ω(n) + 2 * b₃(n) ≡ 2 (mod 4)` and
    `n ≡ m / 2 + 2 * (ω(m) - 1) (mod 4)`, where `b₃(n) = #{p ∣ n : p ≡ 3 (mod 4)}`.
  - Even-`n` case (`2 ∣ n`): symmetric pair of congruences.
* **Theorem 5.7 (`two_cycle_mod_three`):** Exact mod-3 laws: if `3 ∣ m`, then `3 ∤ n`,
  `#{p ∣ n : p ≡ 1 (mod 3)} ≡ #{p ∣ n : p ≡ 2 (mod 3)} (mod 3)`, and `n ≡ m / 3 (mod 3)`
  (and symmetrically when `3 ∣ n`).
* **Theorem 5.8 (`two_cycle_semiprime_giuga`):** For any semiprime 2-cycle `(n, q₁ * q₂)` with
  primes `q₁ < q₂`:
  - Giuga-type congruence: `p ∣ (n / p + q₁ ^ 2)` for every prime `p ∣ n`.
  - Parity & mod-4 structure (`q₁ = 2` vs `3 ≤ q₁`).
  - Unified odd-prime reciprocal bound: `199999 / 100000 < ∑_{p ∣ n, p odd} 1 / p`
    (combining `L(n) > 2 - 10⁻⁵⁵` for `q₁ = 2` and `L(n) > 5 / 2` with `2 ∣ n` for `q₁ ≥ 3`).
* **Theorem 5.9 (`two_cycle_triprime_bounds`):** For any triprime 2-cycle `n < m` with
  `ω(m) = 3`:
  - Universally: `67 ≤ ω(n)` and `10 ^ 137 < n`.
  - If `Odd m`: `Odd n`, `n % 4 = 3`, `m % 4 = ω(n) % 4`, `535 ≤ ω(n)`, and `10 ^ 1647 < n`.
* **Theorem 5.10 (`two_cycle_semiprime_omega_and_size`):** For any semiprime 2-cycle `n < m` with
  `ω(m) = 2` (equivalently `m = q₁ * q₂` with primes `q₁ < q₂`):
  - Universally: `1412 ≤ ω(n)` and `10 ^ 5040 < n` (and `1413 ≤ ω(n)` whenever `Odd m`).
-/

namespace LeanLab.A003415

/-! ### Helper: Squarefree Derivative Sum and Residue-Class Counters -/

/-- Number of prime factors of `n` congruent to `3 (mod 4)`. -/
def countMod4Eq3 (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p ↦ p % 4 = 3).card

/-- Number of prime factors of `n` congruent to `1 (mod 3)`. -/
def countMod3Eq1 (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p ↦ p % 3 = 1).card

/-- Number of prime factors of `n` congruent to `2 (mod 3)`. -/
def countMod3Eq2 (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p ↦ p % 3 = 2).card

/-- For a squarefree positive integer `n`, `arithDeriv n = ∑ p ∈ n.primeFactors, n / p`. -/
theorem arithDeriv_eq_sum_div_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    arithDeriv n = ∑ p ∈ n.primeFactors, n / p := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  rw [arithDeriv_eq_sum_primeFactors]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hv_le1 := (squarefree_iff_factorization_le_one hn0).mp hsq p hpp
  have hv_pos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp))
  have hv1 : n.factorization p = 1 := by omega
  rw [hv1, one_mul]

private theorem odd_prime_mod_four {p : ℕ} (hp : p.Prime) (hne2 : p ≠ 2) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have h2 := hp.two_le
  have hodd : p % 2 = 1 := by
    by_contra hev
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2'
    · omega
    · exact hne2 h2'.symm
  omega

private theorem prime_ne_three_mod_three {p : ℕ} (hp : p.Prime) (hne3 : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  by_contra h
  have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3'
  · omega
  · exact hne3 h3'.symm

private theorem zmod4_sq_eq_one {p : ℕ} (h : p % 4 = 1 ∨ p % 4 = 3) :
    (p : ZMod 4) * (p : ZMod 4) = 1 := by
  have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simp
  rw [hcast]
  rcases h with h1 | h3
  · rw [h1]; decide
  · rw [h3]; decide

private theorem zmod3_sq_eq_one {p : ℕ} (h : p % 3 = 1 ∨ p % 3 = 2) :
    (p : ZMod 3) * (p : ZMod 3) = 1 := by
  have hcast : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff']
    simp
  rw [hcast]
  rcases h with h1 | h2
  · rw [h1]; decide
  · rw [h2]; decide

private theorem odd_zmod4_eq_one_or_three {n : ℕ} (hodd : Odd n) :
    (n : ZMod 4) = 1 ∨ (n : ZMod 4) = 3 := by
  obtain ⟨k, hk⟩ := hodd
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hcast : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by
    rw [ZMod.natCast_eq_natCast_iff']; simp
  rw [hcast]
  rcases hmod with h1 | h3
  · left; rw [h1]; decide
  · right; rw [h3]; decide

/-! ### Theorem 5.6: Exact Mod-4 Derivative Laws for Squarefree Integers and 2-Cycles -/

/-- Exact `ZMod 4` identity for the arithmetic derivative of an odd squarefree integer `n`:
`(arithDeriv n : ZMod 4) = (n : ZMod 4) * (ω(n) + 2 * b₃(n))`. -/
theorem arithDeriv_odd_squarefree_zmod4 {n : ℕ} (hsq : Squarefree n) (hodd : Odd n) :
    (arithDeriv n : ZMod 4) =
      (n : ZMod 4) * ((n.primeFactors.card : ZMod 4) + 2 * (countMod4Eq3 n : ZMod 4)) := by
  rw [arithDeriv_eq_sum_div_of_squarefree hsq, Nat.cast_sum]
  have hterm : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ZMod 4) = (n : ZMod 4) * (p : ZMod 4) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsq1 : (p : ZMod 4) * (p : ZMod 4) = 1 := zmod4_sq_eq_one (odd_prime_mod_four hpp hne2)
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    have hmulZ : (p : ZMod 4) * ((n / p : ℕ) : ZMod 4) = (n : ZMod 4) := by
      rw [← Nat.cast_mul, hmul]
    calc
      ((n / p : ℕ) : ZMod 4) = 1 * ((n / p : ℕ) : ZMod 4) := (one_mul _).symm
      _ = ((p : ZMod 4) * (p : ZMod 4)) * ((n / p : ℕ) : ZMod 4) := by rw [hsq1]
      _ = (p : ZMod 4) * ((p : ZMod 4) * ((n / p : ℕ) : ZMod 4)) := mul_assoc _ _ _
      _ = (p : ZMod 4) * (n : ZMod 4) := by rw [hmulZ]
      _ = (n : ZMod 4) * (p : ZMod 4) := mul_comm _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  -- Split `∑ p ∈ n.primeFactors, (p : ZMod 4)` into `p % 4 = 1` and `p % 4 = 3`
  have hpart : ∑ p ∈ n.primeFactors, (p : ZMod 4) =
      ∑ p ∈ n.primeFactors, ((1 : ZMod 4) + if p % 4 = 3 then (2 : ZMod 4) else 0) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := by
      intro h2; subst h2
      have h2n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := hodd
      omega
    have hcast : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
      rw [ZMod.natCast_eq_natCast_iff']; simp
    rw [hcast]
    rcases odd_prime_mod_four hpp hne2 with h1 | h3
    · simp [h1]
    · simp only [h3, ↓reduceIte]; decide
  rw [hpart, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  unfold countMod4Eq3
  ring

/-- For an odd squarefree integer `n` with `Odd ω(n)`, `arithDeriv n % 4 = ω(n) % 4`
(completely independent of which odd primes divide `n`). -/
theorem arithDeriv_odd_squarefree_mod_four_odd {n : ℕ} (hsq : Squarefree n) (hodd : Odd n)
    (hcard : Odd n.primeFactors.card) :
    arithDeriv n % 4 = n.primeFactors.card % 4 := by
  have hz := arithDeriv_odd_squarefree_zmod4 hsq hodd
  -- Note `n ≡ (-1)^{b3} (mod 4)`!
  have hn_prod : (n : ZMod 4) = (-1 : ZMod 4) ^ (countMod4Eq3 n) := by
    have hrad := rad_eq_self_of_squarefree hsq.ne_zero hsq
    unfold rad at hrad
    have hcast : (n : ZMod 4) = ∏ p ∈ n.primeFactors, (p : ZMod 4) := by
      conv_lhs => rw [← hrad]
      rw [Nat.cast_prod]
    rw [hcast]
    have hterm : ∀ p ∈ n.primeFactors,
        (p : ZMod 4) = if p % 4 = 3 then (-1 : ZMod 4) else 1 := by
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hne2 : p ≠ 2 := by
        intro h2; subst h2
        have h2n := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨k, hk⟩ := hodd
        omega
      have hc : (p : ZMod 4) = ((p % 4 : ℕ) : ZMod 4) := by
        rw [ZMod.natCast_eq_natCast_iff']; simp
      rw [hc]
      rcases odd_prime_mod_four hpp hne2 with h1 | h3
      · simp [h1]
      · simp only [h3, ↓reduceIte]; decide
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    rfl
  rw [hn_prod] at hz
  obtain ⟨k, hk⟩ := hcard
  have hmod_b3 : countMod4Eq3 n % 2 = 0 ∨ countMod4Eq3 n % 2 = 1 := by omega
  have heqZ : (arithDeriv n : ZMod 4) = (n.primeFactors.card : ZMod 4) := by
    rw [hz]
    have hpow : (-1 : ZMod 4) ^ countMod4Eq3 n =
        if countMod4Eq3 n % 2 = 0 then (1 : ZMod 4) else (-1 : ZMod 4) := by
      rcases Nat.even_or_odd (countMod4Eq3 n) with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h0 : countMod4Eq3 n % 2 = 0 := by omega
        simp only [h0, ↓reduceIte]
        rw [ht, ← two_mul, pow_mul]
        norm_num
      · have h1 : countMod4Eq3 n % 2 ≠ 0 := by omega
        simp only [h1, ↓reduceIte]
        rw [ht, pow_succ, pow_mul]
        norm_num
    rw [hpow]
    rcases Nat.even_or_odd (countMod4Eq3 n) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h0 : countMod4Eq3 n % 2 = 0 := by omega
      simp only [h0, ↓reduceIte]
      rw [one_mul, ht]
      have h2t : (2 : ZMod 4) * ((t + t : ℕ) : ZMod 4) = 0 := by
        push_cast
        have h4 : (4 : ZMod 4) = 0 := rfl
        linear_combination t * h4
      rw [h2t, add_zero]
    · have h1 : countMod4Eq3 n % 2 ≠ 0 := by omega
      simp only [h1, ↓reduceIte]
      rw [ht, hk]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination -(k + t + 1) * h4
  exact (ZMod.natCast_eq_natCast_iff' _ _ 4).mp heqZ

/-- For an odd squarefree integer `n` with `Even ω(n)`,
`arithDeriv n % 4 = (ω(n) + 2 * b₃(n)) % 4`. -/
theorem arithDeriv_odd_squarefree_mod_four_even {n : ℕ} (hsq : Squarefree n) (hodd : Odd n)
    (hcard : Even n.primeFactors.card) :
    arithDeriv n % 4 = (n.primeFactors.card + 2 * countMod4Eq3 n) % 4 := by
  have hz := arithDeriv_odd_squarefree_zmod4 hsq hodd
  obtain ⟨k, hk⟩ := hcard
  have heqZ : (arithDeriv n : ZMod 4) =
      ((n.primeFactors.card + 2 * countMod4Eq3 n : ℕ) : ZMod 4) := by
    rw [hz]
    rcases odd_zmod4_eq_one_or_three hodd with h1 | h3
    · rw [h1, one_mul]; push_cast; rfl
    · rw [h3, hk]
      push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination (k + countMod4Eq3 n) * h4
  exact (ZMod.natCast_eq_natCast_iff' _ _ 4).mp heqZ

/-- For an even squarefree integer `m = 2 * m₀` (`m₀` odd),
`arithDeriv m % 4 = (m / 2 + 2 * (m.primeFactors.card - 1)) % 4`. -/
theorem arithDeriv_even_squarefree_mod_four {m : ℕ} (hsq : Squarefree m) (h2 : 2 ∣ m) :
    arithDeriv m % 4 = (m / 2 + 2 * (m.primeFactors.card - 1)) % 4 := by
  obtain ⟨m0, hm0⟩ := h2
  have hm_eq : m / 2 = m0 := by omega
  have hsq_m0 : Squarefree m0 := hsq.squarefree_of_dvd (by rw [hm0]; exact dvd_mul_left m0 2)
  have hndvd2 : ¬ 2 ∣ m0 := by
    intro h2m0
    have hu : IsUnit (2 : ℕ) :=
      hsq 2 (by rw [hm0]; obtain ⟨k, hk⟩ := h2m0; exact ⟨k, by omega⟩)
    rw [Nat.isUnit_iff] at hu
    omega
  have hodd_m0 : Odd m0 := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime 2 m0 := Nat.prime_two.coprime_iff_not_dvd.mpr hndvd2
  have hcard : m.primeFactors.card = m0.primeFactors.card + 1 := by
    rw [hm0, hcop.primeFactors_mul, Finset.card_union_of_disjoint hcop.disjoint_primeFactors,
      Nat.prime_two.primeFactors, Finset.card_singleton]
    omega
  have hd : arithDeriv m = m0 + 2 * arithDeriv m0 := by
    rw [hm0, arithDeriv_mul, arithDeriv_prime Nat.prime_two, one_mul]
  have hmod2 : arithDeriv m0 % 2 = m0.primeFactors.card % 2 :=
    arithDeriv_odd_squarefree_mod_two hsq_m0 hodd_m0
  rw [hd, hm_eq, hcard]
  omega

/-- **Theorem 5.6 (Exact Mod-4 Law for 2-Cycles):** For any nontrivial 2-cycle `(n, m)`:
1. If both `n` and `m` are odd, then `m % 4 = ω(n) % 4` and `n % 4 = ω(m) % 4`.
2. If `2 ∣ m`, then `Odd n`, `Even ω(n)`, `(ω(n) + 2 * b₃(n)) % 4 = 2`, and
   `n % 4 = (m / 2 + 2 * (ω(m) - 1)) % 4`.
3. If `2 ∣ n`, then `Odd m`, `Even ω(m)`, `(ω(m) + 2 * b₃(m)) % 4 = 2`, and
   `m % 4 = (n / 2 + 2 * (ω(n) - 1)) % 4`. -/
theorem two_cycle_mod_four {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hne : n ≠ m) :
    (Odd n → Odd m → m % 4 = n.primeFactors.card % 4 ∧ n % 4 = m.primeFactors.card % 4) ∧
    (2 ∣ m → Odd n ∧ Even n.primeFactors.card ∧
      (n.primeFactors.card + 2 * countMod4Eq3 n) % 4 = 2 ∧
      n % 4 = (m / 2 + 2 * (m.primeFactors.card - 1)) % 4) ∧
    (2 ∣ n → Odd m ∧ Even m.primeFactors.card ∧
      (m.primeFactors.card + 2 * countMod4Eq3 m) % 4 = 2 ∧
      m % 4 = (n / 2 + 2 * (n.primeFactors.card - 1)) % 4) := by
  obtain ⟨hsq_n, hsq_m, hcop, _⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hnot_both : ¬ (2 ∣ n ∧ 2 ∣ m) := by
    rintro ⟨h2n, h2m⟩
    exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2n h2m)
  have heven_case : ∀ a b, arithDeriv a = b → arithDeriv b = a →
      Squarefree a → Squarefree b → ¬ (2 ∣ a ∧ 2 ∣ b) → 2 ∣ b →
      Odd a ∧ Even a.primeFactors.card ∧
      (a.primeFactors.card + 2 * countMod4Eq3 a) % 4 = 2 ∧
      a % 4 = (b / 2 + 2 * (b.primeFactors.card - 1)) % 4 := by
    intro a b hab hba hsq_a hsq_b hnb h2b
    have hndvd2a : ¬ 2 ∣ a := fun h ↦ hnb ⟨h, h2b⟩
    have hodd_a : Odd a := Nat.odd_iff.mpr (by omega)
    have hmod2 := arithDeriv_odd_squarefree_mod_two hsq_a hodd_a
    rw [hab] at hmod2
    have hb2 : b % 2 = 0 := Nat.mod_eq_zero_of_dvd h2b
    have hev_a : Even a.primeFactors.card := Nat.even_iff.mpr (by omega)
    have hmod4 := arithDeriv_odd_squarefree_mod_four_even hsq_a hodd_a hev_a
    rw [hab] at hmod4
    have hb_mod4 : b % 4 = 2 := by
      have hndvd4 : ¬ 4 ∣ b := fun h4 ↦ by
        have hu : IsUnit (2 : ℕ) := hsq_b 2 (by simpa using h4)
        rw [Nat.isUnit_iff] at hu
        omega
      omega
    have hba4 := arithDeriv_even_squarefree_mod_four hsq_b h2b
    rw [hba] at hba4
    exact ⟨hodd_a, hev_a, by omega, hba4⟩
  refine ⟨?_, heven_case n m hnm hmn hsq_n hsq_m hnot_both,
    heven_case m n hmn hnm hsq_m hsq_n (fun ⟨h1, h2⟩ ↦ hnot_both ⟨h2, h1⟩)⟩
  intro hodd_n hodd_m
  have hmod2_n := arithDeriv_odd_squarefree_mod_two hsq_n hodd_n
  have hmod2_m := arithDeriv_odd_squarefree_mod_two hsq_m hodd_m
  rw [hnm] at hmod2_n
  rw [hmn] at hmod2_m
  have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd_m
  have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
  have hcard_n : Odd n.primeFactors.card := Nat.odd_iff.mpr (by omega)
  have hcard_m : Odd m.primeFactors.card := Nat.odd_iff.mpr (by omega)
  have h4n := arithDeriv_odd_squarefree_mod_four_odd hsq_n hodd_n hcard_n
  have h4m := arithDeriv_odd_squarefree_mod_four_odd hsq_m hodd_m hcard_m
  rw [hnm] at h4n
  rw [hmn] at h4m
  exact ⟨h4n, h4m⟩

/-! ### Theorem 5.7: Exact Mod-3 Derivative Law for Squarefree Integers and 2-Cycles -/

/-- For a squarefree integer `n` not divisible by `3`,
`(arithDeriv n : ZMod 3) = (n : ZMod 3) * (d₁(n) - d₂(n))`. -/
theorem arithDeriv_squarefree_zmod3 {n : ℕ} (hsq : Squarefree n) (h3 : ¬ 3 ∣ n) :
    (arithDeriv n : ZMod 3) =
      (n : ZMod 3) * ((countMod3Eq1 n : ZMod 3) - (countMod3Eq2 n : ZMod 3)) := by
  rw [arithDeriv_eq_sum_div_of_squarefree hsq, Nat.cast_sum]
  have hterm : ∀ p ∈ n.primeFactors, ((n / p : ℕ) : ZMod 3) = (n : ZMod 3) * (p : ZMod 3) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hne3 : p ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hsq1 : (p : ZMod 3) * (p : ZMod 3) = 1 :=
      zmod3_sq_eq_one (prime_ne_three_mod_three hpp hne3)
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    have hmulZ : (p : ZMod 3) * ((n / p : ℕ) : ZMod 3) = (n : ZMod 3) := by
      rw [← Nat.cast_mul, hmul]
    calc
      ((n / p : ℕ) : ZMod 3) = 1 * ((n / p : ℕ) : ZMod 3) := (one_mul _).symm
      _ = ((p : ZMod 3) * (p : ZMod 3)) * ((n / p : ℕ) : ZMod 3) := by rw [hsq1]
      _ = (p : ZMod 3) * ((p : ZMod 3) * ((n / p : ℕ) : ZMod 3)) := mul_assoc _ _ _
      _ = (p : ZMod 3) * (n : ZMod 3) := by rw [hmulZ]
      _ = (n : ZMod 3) * (p : ZMod 3) := mul_comm _ _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hsplit : ∑ p ∈ n.primeFactors, (p : ZMod 3) =
      ∑ p ∈ n.primeFactors,
        ((if p % 3 = 1 then (1 : ZMod 3) else 0) - (if p % 3 = 2 then (1 : ZMod 3) else 0)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hne3 : p ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hcast : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff']; simp
    rw [hcast]
    rcases prime_ne_three_mod_three hpp hne3 with h1 | h2
    · simp [h1]
    · simp only [h2, OfNat.ofNat_ne_one, ↓reduceIte, zero_sub]; decide
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
  rfl

/-- **Theorem 5.7 (Exact Mod-3 Law for 2-Cycles):** In any nontrivial 2-cycle `(n, m)`:
- If `3 ∣ m`, then `¬ 3 ∣ n`, `d₁(n) % 3 = d₂(n) % 3`, and `n % 3 = (m / 3) % 3`.
- Symmetrically, if `3 ∣ n`, then `¬ 3 ∣ m`, `d₁(m) % 3 = d₂(m) % 3`, and `m % 3 = (n / 3) % 3`. -/
theorem two_cycle_mod_three {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hne : n ≠ m) :
    (3 ∣ m → ¬ 3 ∣ n ∧ countMod3Eq1 n % 3 = countMod3Eq2 n % 3 ∧ n % 3 = (m / 3) % 3) ∧
    (3 ∣ n → ¬ 3 ∣ m ∧ countMod3Eq1 m % 3 = countMod3Eq2 m % 3 ∧ m % 3 = (n / 3) % 3) := by
  obtain ⟨hsq_n, hsq_m, hcop, _⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hside : ∀ a b, arithDeriv a = b → arithDeriv b = a →
      Squarefree a → Nat.Coprime a b → 3 ∣ b →
      ¬ 3 ∣ a ∧ countMod3Eq1 a % 3 = countMod3Eq2 a % 3 ∧ a % 3 = (b / 3) % 3 := by
    intro a b hab hba hsq_a hcop_ab h3b
    have hndvd3 : ¬ 3 ∣ a := fun h3a ↦
      Nat.prime_three.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd h3a h3b)
    have hz := arithDeriv_squarefree_zmod3 hsq_a hndvd3
    rw [hab] at hz
    have hb0 : (b : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff b 3).mpr h3b
    have ha0 : (a : ZMod 3) ≠ 0 := mt (ZMod.natCast_eq_zero_iff a 3).mp hndvd3
    have hdiff0 : (countMod3Eq1 a : ZMod 3) - (countMod3Eq2 a : ZMod 3) = 0 := by
      have hmul0 : (a : ZMod 3) * ((countMod3Eq1 a : ZMod 3) - (countMod3Eq2 a : ZMod 3)) = 0 := by
        rw [← hz, hb0]
      exact (mul_eq_zero.mp hmul0).resolve_left ha0
    have hd_eq : countMod3Eq1 a % 3 = countMod3Eq2 a % 3 :=
      (ZMod.natCast_eq_natCast_iff' _ _ 3).mp (sub_eq_zero.mp hdiff0)
    obtain ⟨b0, hb0_eq⟩ := h3b
    have hmod3 : a % 3 = (b / 3) % 3 := by
      rw [← hba, hb0_eq, arithDeriv_mul, arithDeriv_prime Nat.prime_three, one_mul]
      omega
    exact ⟨hndvd3, hd_eq, hmod3⟩
  exact ⟨hside n m hnm hmn hsq_n hcop, hside m n hmn hnm hsq_m hcop.symm⟩

/-! ### Theorem 5.8: Semiprime `m = q₁ * q₂` Giuga Congruence & Universal Reciprocal Bound -/

/-- No nontrivial 2-cycle `(n, m)` with `n < m` can have `m` prime (`ω(m) ≥ 2`). -/
theorem two_cycle_omega_ge_two {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hlt : n < m) : 2 ≤ m.primeFactors.card := by
  obtain ⟨_, hsq_m, _, _⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, ne_of_lt hlt⟩
  have hm0 : m ≠ 0 := hsq_m.ne_zero
  by_contra hlt2
  have hcases : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 := by omega
  rcases hcases with h0 | h1
  · have hm1 : m = 1 := by
      have hrad := rad_eq_self_of_squarefree hm0 hsq_m
      unfold rad at hrad
      rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hrad
      exact hrad.symm
    have : arithDeriv 1 = 0 := arithDeriv_one
    rw [hm1, this] at hmn
    have : arithDeriv 0 = 0 := arithDeriv_zero
    rw [← hmn, this] at hnm
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpmem : p ∈ m.primeFactors := by rw [hp]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hmp : m = p := by
      have hrad := rad_eq_self_of_squarefree hm0 hsq_m
      unfold rad at hrad
      rw [hp, Finset.prod_singleton] at hrad
      exact hrad.symm
    have hn1 : n = 1 := by rw [← hmn, hmp, arithDeriv_prime hpp]
    have hm0' : m = 0 := by rw [← hnm, hn1, arithDeriv_one]
    omega

/-- **Theorem 5.8 (Semiprime 2-Cycle Giuga Congruence & Universal Reciprocal Bound):**
If `(n, q₁ * q₂)` is a nontrivial 2-cycle with primes `q₁ < q₂`, then:
1. **Giuga congruence:** `p ∣ (n / p + q₁ ^ 2)` for every prime `p ∣ n`.
2. If `q₁ = 2`, then `Odd n`, `Even ω(n)`, `(ω(n) + 2 * b₃(n)) % 4 = 2`, `n % 4 = (q₂ + 2) % 4`,
   and `(199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, 1 / p`.
3. If `3 ≤ q₁`, then `2 ∣ n` and `(5 : ℚ) / 2 < ∑ p ∈ n.primeFactors, 1 / p`.
4. **Unified bound (all `q₁ < q₂`):**
   `(199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors.erase 2, (1 : ℚ) / (p : ℚ)`. -/
theorem two_cycle_semiprime_giuga {n q1 q2 : ℕ} (hq1 : q1.Prime) (hq2 : q2.Prime) (hq12 : q1 < q2)
    (hnm : arithDeriv n = q1 * q2) (hmn : arithDeriv (q1 * q2) = n) (hne : n ≠ q1 * q2) :
    (∀ p ∈ n.primeFactors, p ∣ n / p + q1 ^ 2) ∧
    (q1 = 2 → Odd n ∧ Even n.primeFactors.card ∧
      (n.primeFactors.card + 2 * countMod4Eq3 n) % 4 = 2 ∧
      n % 4 = (q2 + 2) % 4 ∧
      (199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)) ∧
    (3 ≤ q1 → 2 ∣ n ∧ (5 : ℚ) / 2 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)) ∧
    ((199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors.erase 2, (1 : ℚ) / (p : ℚ)) := by
  obtain ⟨hsq_n, hndvd_q1, hn_eq, hdn_eq⟩ :=
    (two_cycle_semiprime_iff hq1 hq2 hq12).mp ⟨hnm, hmn, hne⟩
  have hn0 : n ≠ 0 := hsq_n.ne_zero
  have hmax := two_cycle_max_gt hnm hmn hne
  have hlt_nm : n < q1 * q2 := by
    have h1 := hq1.two_le; have h2 := hq2.two_le; nlinarith only [hn_eq, hq12, h1, h2]
  have hm_gt : 296 * 10 ^ 54 < q1 * q2 := by
    rwa [max_eq_right (le_of_lt hlt_nm)] at hmax
  -- 1. Giuga congruence `p ∣ n / p + q1 ^ 2`
  have hgiuga : ∀ p ∈ n.primeFactors, p ∣ n / p + q1 ^ 2 := by
    intro p hp
    have hsum_eq : arithDeriv n = n / p + ∑ r ∈ n.primeFactors.erase p, n / r := by
      rw [arithDeriv_eq_sum_div_of_squarefree hsq_n, Finset.add_sum_erase _ _ hp]
    have hadd_eq : n / p + q1 ^ 2 + ∑ r ∈ n.primeFactors.erase p, n / r = q1 * n := by
      have h1 : arithDeriv n + q1 ^ 2 = q1 * n := by
        rw [hnm, hn_eq]; ring
      linarith
    have hp_dvd_qn : p ∣ q1 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) q1
    have hp_dvd_rest : p ∣ ∑ r ∈ n.primeFactors.erase p, n / r := by
      refine Finset.dvd_sum fun r hr ↦ ?_
      have hrne : r ≠ p := (Finset.mem_erase.mp hr).1
      have hrmem : r ∈ n.primeFactors := (Finset.mem_erase.mp hr).2
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hrp := Nat.prime_of_mem_primeFactors hrmem
      have hcop_pr : Nat.Coprime p r := (Nat.coprime_primes hpp hrp).mpr hrne.symm
      have hmul_r : r * (n / r) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hrmem)
      exact hcop_pr.dvd_of_dvd_mul_left (hmul_r.symm ▸ Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.dvd_add_left hp_dvd_rest).mp (hadd_eq.symm ▸ hp_dvd_qn)
  -- Express `∑ p ∈ n.primeFactors, 1 / p` as `(q1 * q2 : ℚ) / (q1 + q2 : ℚ)`
  have hLn_eq : ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) =
      ((q1 : ℚ) * (q2 : ℚ)) / ((q1 : ℚ) + (q2 : ℚ)) := by
    rw [← logAd_of_squarefree hn0 hsq_n]
    unfold logAd
    rw [hnm, hn_eq]
    push_cast
    rfl
  -- 2. Case `q1 = 2`
  have hcase2 : q1 = 2 → Odd n ∧ Even n.primeFactors.card ∧
      (n.primeFactors.card + 2 * countMod4Eq3 n) % 4 = 2 ∧
      n % 4 = (q2 + 2) % 4 ∧
      (199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    intro hq1_eq
    subst hq1_eq
    have h2m : 2 ∣ 2 * q2 := dvd_mul_right 2 q2
    have hmod4 := (two_cycle_mod_four hnm hmn hne).2.1 h2m
    have hq2_gt : 10 ^ 55 < q2 := by omega
    have hLn_gt : (199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
      rw [hLn_eq]
      push_cast
      have hden : (0 : ℚ) < (2 : ℚ) + (q2 : ℚ) := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hden]
      have hq2Q : (10 ^ 55 : ℚ) < (q2 : ℚ) := by exact_mod_cast hq2_gt
      linarith
    have hn_mod4 : n % 4 = (q2 + 2) % 4 := by omega
    exact ⟨hmod4.1, hmod4.2.1, hmod4.2.2.1, hn_mod4, hLn_gt⟩
  -- 3. Case `3 ≤ q1`
  have hcase3 : 3 ≤ q1 → 2 ∣ n ∧ (5 : ℚ) / 2 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    intro h3
    have hodd1 : q1 % 2 = 1 := by
      rcases hq1.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hodd2 : q2 % 2 = 1 := by
      rcases hq2.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have h2n : 2 ∣ n := by rw [hn_eq]; omega
    have hLn_gt : (5 : ℚ) / 2 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
      rw [hLn_eq]
      have hden : (0 : ℚ) < (q1 : ℚ) + (q2 : ℚ) := by positivity
      rw [div_lt_div_iff₀ (by norm_num) hden]
      by_cases hq1_3 : q1 = 3
      · subst hq1_3
        push_cast
        have hq2_gt : 100 < q2 := by omega
        have hq2Q : (100 : ℚ) < (q2 : ℚ) := by exact_mod_cast hq2_gt
        linarith
      · have h5 : 5 ≤ q1 := by
          have hne4 : q1 ≠ 4 := fun h ↦ by rw [h] at hq1; norm_num at hq1
          omega
        have h5Q : (5 : ℚ) ≤ (q1 : ℚ) := by exact_mod_cast h5
        have hltQ : (q1 : ℚ) < (q2 : ℚ) := by exact_mod_cast hq12
        nlinarith only [h5Q, hltQ]
    exact ⟨h2n, hLn_gt⟩
  -- 4. Unified odd-prime reciprocal bound
  have hunified : (199999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors.erase 2, (1 : ℚ) / (p : ℚ) := by
    by_cases hq1_2 : q1 = 2
    · have hnot2 : 2 ∉ n.primeFactors := by
        intro hmem
        exact hndvd_q1 (hq1_2 ▸ Nat.dvd_of_mem_primeFactors hmem)
      rw [Finset.erase_eq_of_notMem hnot2]
      exact (hcase2 hq1_2).2.2.2.2
    · have h3 : 3 ≤ q1 := by have := hq1.two_le; omega
      obtain ⟨h2n, hLn_gt⟩ := hcase3 h3
      have h2mem : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
      have hsplit : (1 : ℚ) / 2 + ∑ p ∈ n.primeFactors.erase 2, (1 : ℚ) / (p : ℚ) =
          ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
        simpa using Finset.add_sum_erase n.primeFactors (fun p ↦ (1 : ℚ) / (p : ℚ)) h2mem
      linarith
  exact ⟨hgiuga, hcase2, hcase3, hunified⟩

/-! ### Reusable Filtered Prime-Reciprocal and Primorial Lower Bound Engine -/

namespace SmallOmegaCert

/-- Small primes up to `23` (`29^2 = 841 > 617`). -/
def smallPrimes23 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- Fast primality check exact for all `n < 841 = 29^2`. -/
def isPrime841 (n : ℕ) : Bool :=
  2 ≤ n && n < 841 && smallPrimes23.all fun d ↦ d == n || n % d != 0

private theorem smallPrimes23_complete :
    ((List.range 29).all fun d ↦ !decide d.Prime || d ∈ smallPrimes23) = true := by
  decide

private theorem isPrime841_iff {n : ℕ} (hn : n < 841) : isPrime841 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime841, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hn2, _⟩, hdiv⟩ := h
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    by_cases h1 : n.Prime
    · exact h1
    · exfalso
      have hsq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) h1
      have hlt29 : n.minFac < 29 := by nlinarith
      have hchk := List.all_eq_true.mp smallPrimes23_complete n.minFac
        (List.mem_range.mpr hlt29)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at hchk
      have hmem : n.minFac ∈ smallPrimes23 := hchk.resolve_left (not_not.mpr hmf_prime)
      rcases hdiv n.minFac hmem with heq | hmod
      · exact h1 (heq ▸ hmf_prime)
      · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    simp only [isPrime841, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨⟨hp.two_le, hn⟩, fun d hd ↦ ?_⟩
    have hd2 : 2 ≤ d := by
      simp only [smallPrimes23, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases hdn : d = n
    · exact Or.inl hdn
    · refine Or.inr fun hmod ↦ ?_
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · omega
      · exact hdn h2

/-- Primes `≤ M` (`M < 841`) excluding a forbidden list `skip`, built in 64-element blocks
so kernel `decide` never hits recursion depth limits. -/
def primesSkip (M : ℕ) (skip : List ℕ) : List ℕ :=
  (List.range (M / 64 + 1)).flatMap fun b ↦
    ((List.range 64).map fun i ↦ 64 * b + i).filter fun p ↦
      p ≤ M && isPrime841 p && skip.all fun s ↦ s != p

private theorem primesSkip_nodup (M : ℕ) (skip : List ℕ) : (primesSkip M skip).Nodup := by
  unfold primesSkip
  rw [List.nodup_flatMap]
  refine ⟨fun b _ ↦ ?_, ?_⟩
  · refine List.Nodup.filter _ ?_
    refine List.Nodup.map ?_ List.nodup_range
    intro i j hij; dsimp only at hij; omega
  · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro b1 b2 _ _ hne x hx1 hx2
    simp only [List.mem_filter, List.mem_map, List.mem_range] at hx1 hx2
    obtain ⟨⟨i1, hi1, rfl⟩, _⟩ := hx1
    obtain ⟨⟨i2, hi2, heq⟩, _⟩ := hx2
    omega

private theorem mem_primesSkip_iff {M : ℕ} (hM : M < 841) (skip : List ℕ) (p : ℕ) :
    p ∈ primesSkip M skip ↔ p ≤ M ∧ p.Prime ∧ p ∉ skip := by
  simp only [primesSkip, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨_, _, ⟨_, _, rfl⟩, ⟨hple, hpr⟩, hns⟩
    refine ⟨hple, (isPrime841_iff (by omega)).mp hpr, fun hmem ↦ hns _ hmem rfl⟩
  · rintro ⟨hple, hpr, hns⟩
    refine ⟨p / 64, by omega, ⟨p % 64, Nat.mod_lt p (by norm_num), by omega⟩,
      ⟨hple, (isPrime841_iff (by omega)).mpr hpr⟩, fun s hs heq ↦ hns (heq ▸ hs)⟩

/-- Integer-scaled reciprocal sum upper bound with scale `K = 10^7`:
`∑_{p ∈ primesSkip M skip} 1 / p ≤ scaledSkip M skip / 10^7`. -/
def scaledSkip (M : ℕ) (skip : List ℕ) : ℕ :=
  ((primesSkip M skip).map fun p ↦ 10000000 / p + 1).sum

/-- For any set `S` of primes disjoint from `skip` with `S.card ≤ (primesSkip M skip).length`,
`∑ p ∈ S, 1 / p ≤ scaledSkip M skip / 10^7`. -/
theorem sum_recip_le_scaledSkip {S : Finset ℕ} {M : ℕ} {skip : List ℕ}
    (hM1 : 1 ≤ M) (hM2 : M < 841)
    (hprime : ∀ p ∈ S, p.Prime)
    (hskip : ∀ p ∈ S, p ∉ skip)
    (hcard : S.card ≤ (primesSkip M skip).length) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ (scaledSkip M skip : ℚ) / 10000000 := by
  have hPcard0 : (primesSkip M skip).toFinset.card = (primesSkip M skip).length :=
    List.toFinset_card_of_nodup (primesSkip_nodup M skip)
  have hPmem : ∀ p, p ∈ (primesSkip M skip).toFinset ↔ p ≤ M ∧ p.Prime ∧ p ∉ skip := fun p ↦ by
    rw [List.mem_toFinset, mem_primesSkip_iff hM2 skip]
  -- Step 1: `∑_{p ∈ S} 1/p ≤ ∑_{p ∈ P} 1/p`
  have hle_P : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤
      ∑ p ∈ (primesSkip M skip).toFinset, (1 : ℚ) / (p : ℚ) := by
    generalize (primesSkip M skip).toFinset = P at hPcard0 hPmem ⊢
    have hS_split : S = (S ∩ P) ∪ (S \ P) := (TwoCycleCert.finset_inter_union_sdiff S P).symm
    have hP_split : P = (S ∩ P) ∪ (P \ S) := by
      rw [Finset.inter_comm]; exact (TwoCycleCert.finset_inter_union_sdiff P S).symm
    have hdisj_S : Disjoint (S ∩ P) (S \ P) := TwoCycleCert.finset_disjoint_inter_sdiff S P
    have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
      rw [Finset.inter_comm]; exact TwoCycleCert.finset_disjoint_inter_sdiff P S
    have hcard_diff : (S \ P).card ≤ (P \ S).card := by
      have h1 : S.card = (S ∩ P).card + (S \ P).card := by
        rw [← Finset.card_union_of_disjoint hdisj_S, ← hS_split]
      have h2 : P.card = (S ∩ P).card + (P \ S).card := by
        rw [← Finset.card_union_of_disjoint hdisj_P, ← hP_split]
      omega
    have hMQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
    have hS_ub : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by
      calc
        ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ∑ _q ∈ S \ P, (1 : ℚ) / (M : ℚ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqS := (Finset.mem_sdiff.mp hq).1
          have hqP := (Finset.mem_sdiff.mp hq).2
          have hqgt : M < q := by
            by_contra hle
            exact hqP ((hPmem q).mpr ⟨by omega, hprime q hqS, hskip q hqS⟩)
          exact one_div_le_one_div_of_le hMQ (by exact_mod_cast le_of_lt hqgt)
        _ = ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hP_lb : ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
      calc
        ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) = ∑ _p ∈ P \ S, (1 : ℚ) / (M : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have ⟨hple, hpp, _⟩ := (hPmem p).mp (Finset.mem_sdiff.mp hp).1
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpp.pos) (by exact_mod_cast hple)
    have hmid : ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) ≤
        ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff)
        (div_nonneg zero_le_one (le_of_lt hMQ))
    have hdiff_le : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) :=
      le_trans hS_ub (le_trans hmid hP_lb)
    calc
      ∑ p ∈ S, (1 : ℚ) / (p : ℚ)
        = ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) := by
          rw [← Finset.sum_union hdisj_S, ← hS_split]
      _ ≤ ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) :=
          add_le_add le_rfl hdiff_le
      _ = ∑ p ∈ P, (1 : ℚ) / (p : ℚ) := by
          rw [← Finset.sum_union hdisj_P, ← hP_split]
  -- Step 2: `∑_{p ∈ P} 1/p ≤ scaledSkip M skip / 10^7`
  refine le_trans hle_P ?_
  have hsum : ∑ p ∈ (primesSkip M skip).toFinset, (1 : ℚ) / (p : ℚ) ≤
      ∑ p ∈ (primesSkip M skip).toFinset, (((10000000 / p + 1 : ℕ) : ℚ) / 10000000) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpp := ((mem_primesSkip_iff hM2 skip p).mp (List.mem_toFinset.mp hp)).2.1
    have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hpp.pos
    rw [div_le_div_iff₀ hpQ (by norm_num)]
    have hnat : 10000000 < p * (10000000 / p + 1) := by
      have hdm := Nat.div_add_mod 10000000 p
      have hmod := Nat.mod_lt 10000000 hpp.pos
      nlinarith
    have hQ : (10000000 : ℚ) < (p : ℚ) * ((10000000 / p + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith
  refine le_trans hsum ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have heq : ∑ p ∈ (primesSkip M skip).toFinset, ((10000000 / p + 1 : ℕ) : ℚ) =
      (scaledSkip M skip : ℚ) := by
    unfold scaledSkip
    rw [← Nat.cast_sum]
    congr 1
    rw [List.sum_toFinset _ (primesSkip_nodup M skip)]
  exact le_of_eq heq

/-- Product lower bound: if `S` is a set of primes disjoint from `skip` with
`(primesSkip M skip).length ≤ S.card`, then `(primesSkip M skip).prod ≤ ∏ p ∈ S, p`. -/
theorem prod_primesSkip_le {S : Finset ℕ} {M : ℕ} {skip : List ℕ}
    (hM1 : 1 ≤ M) (hM2 : M < 841)
    (hprime : ∀ p ∈ S, p.Prime)
    (hskip : ∀ p ∈ S, p ∉ skip)
    (hcard : (primesSkip M skip).length ≤ S.card) :
    (primesSkip M skip).prod ≤ ∏ p ∈ S, p := by
  have hPprod : (primesSkip M skip).prod = ∏ p ∈ (primesSkip M skip).toFinset, p := by
    simpa using (List.prod_toFinset id (primesSkip_nodup M skip)).symm
  rw [hPprod]
  have hPcard0 : (primesSkip M skip).toFinset.card = (primesSkip M skip).length :=
    List.toFinset_card_of_nodup (primesSkip_nodup M skip)
  have hPmem : ∀ p, p ∈ (primesSkip M skip).toFinset ↔ p ≤ M ∧ p.Prime ∧ p ∉ skip := fun p ↦ by
    rw [List.mem_toFinset, mem_primesSkip_iff hM2 skip]
  generalize (primesSkip M skip).toFinset = P at hPcard0 hPmem ⊢
  have hS_split : S = (S ∩ P) ∪ (S \ P) := (TwoCycleCert.finset_inter_union_sdiff S P).symm
  have hP_split : P = (S ∩ P) ∪ (P \ S) := by
    rw [Finset.inter_comm]; exact (TwoCycleCert.finset_inter_union_sdiff P S).symm
  have hdisj_S : Disjoint (S ∩ P) (S \ P) := TwoCycleCert.finset_disjoint_inter_sdiff S P
  have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
    rw [Finset.inter_comm]; exact TwoCycleCert.finset_disjoint_inter_sdiff P S
  have hcard_diff : (P \ S).card ≤ (S \ P).card := by
    have h1 : S.card = (S ∩ P).card + (S \ P).card := by
      rw [← Finset.card_union_of_disjoint hdisj_S, ← hS_split]
    have h2 : P.card = (S ∩ P).card + (P \ S).card := by
      rw [← Finset.card_union_of_disjoint hdisj_P, ← hP_split]
    omega
  have hP_ub : ∏ p ∈ P \ S, p ≤ M ^ (P \ S).card := by
    calc
      ∏ p ∈ P \ S, p ≤ ∏ _p ∈ P \ S, M := by
        refine Finset.prod_le_prod' fun p hp ↦ ?_
        exact ((hPmem p).mp (Finset.mem_sdiff.mp hp).1).1
      _ = M ^ (P \ S).card := Finset.prod_const M
  have hS_lb : M ^ (S \ P).card ≤ ∏ q ∈ S \ P, q := by
    calc
      M ^ (S \ P).card = ∏ _q ∈ S \ P, M := (Finset.prod_const M).symm
      _ ≤ ∏ q ∈ S \ P, q := by
        refine Finset.prod_le_prod' fun q hq ↦ ?_
        have hqS := (Finset.mem_sdiff.mp hq).1
        have hqP := (Finset.mem_sdiff.mp hq).2
        by_contra hlt
        exact hqP ((hPmem q).mpr ⟨by omega, hprime q hqS, hskip q hqS⟩)
  have hpow : M ^ (P \ S).card ≤ M ^ (S \ P).card := Nat.pow_le_pow_right hM1 hcard_diff
  have hdiff : ∏ p ∈ P \ S, p ≤ ∏ q ∈ S \ P, q := le_trans hP_ub (le_trans hpow hS_lb)
  calc
    ∏ p ∈ P, p = (∏ p ∈ S ∩ P, p) * (∏ p ∈ P \ S, p) := by
      rw [← Finset.prod_union hdisj_P, ← hP_split]
    _ ≤ (∏ p ∈ S ∩ P, p) * (∏ q ∈ S \ P, q) := Nat.mul_le_mul_left _ hdiff
    _ = ∏ p ∈ S, p := by rw [← Finset.prod_union hdisj_S, ← hS_split]

-- Concrete kernel certificates for the three triprime subcases (`M ≤ 617 < 841`):
private theorem cert_tri_23_len : (primesSkip 337 [2, 3]).length = 66 := by decide
private theorem cert_tri_23_sum : scaledSkip 337 [2, 3] ≤ 11999900 := by decide
private theorem cert_tri_23_prod_len : (primesSkip 347 [2, 3]).length = 67 := by decide
private theorem cert_tri_23_prod : 10 ^ 137 < (primesSkip 347 [2, 3]).prod := by decide

private theorem cert_tri_25_len : (primesSkip 613 [2, 5]).length = 110 := by decide
private theorem cert_tri_25_sum : scaledSkip 613 [2, 5] ≤ 14285700 := by decide
private theorem cert_tri_25_prod_len : (primesSkip 617 [2, 5]).length = 111 := by decide
private theorem cert_tri_25_prod : 10 ^ 254 < (primesSkip 617 [2, 5]).prod := by decide

private theorem cert_tri_2ge7_len : (primesSkip 383 [2]).length = 75 := by decide
private theorem cert_tri_2ge7_sum : scaledSkip 383 [2] ≤ 15555500 := by decide
private theorem cert_tri_2ge7_prod_len : (primesSkip 389 [2]).length = 76 := by decide
private theorem cert_tri_2ge7_prod : 10 ^ 158 < (primesSkip 389 [2]).prod := by decide

/-! #### 2-Level Block Certificates for Large Odd-Prime Cutoffs (`M ≤ 11789 < 109^2`) -/

/-- Small primes up to `107` (`109^2 = 11881 > 11789`). -/
def smallPrimes107 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107]

/-- Fast odd-primality check exact for all `n < 11881 = 109^2`. -/
def isOddPrime11881 (n : ℕ) : Bool :=
  3 ≤ n && n < 11881 && n % 2 == 1 &&
    smallPrimes107.all fun d ↦ d == n || n % d != 0

private theorem smallPrimes107_complete_aux :
    ((List.range 109).all fun d ↦
      !(2 ≤ d && [2, 3, 5, 7].all fun q ↦ q == d || d % q != 0) || d ∈ smallPrimes107) = true := by
  decide

private theorem prime_mem_smallPrimes107 {d : ℕ} (hd : d < 109) (hp : d.Prime) :
    d ∈ smallPrimes107 := by
  have hchk := List.all_eq_true.mp smallPrimes107_complete_aux d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.all_eq_false, decide_eq_true_eq] at hchk
  rcases hchk with (h2 | ⟨q, hq, hfail⟩) | hmem
  · exact absurd hp.two_le h2
  · exfalso
    simp only [beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hfail
    have hq2 : 2 ≤ q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hfail.2) with h1 | h2
    · omega
    · exact hfail.1 h2
  · exact hmem

private theorem isOddPrime11881_iff {n : ℕ} (hn : n < 11881) :
    isOddPrime11881 n = true ↔ n.Prime ∧ n ≠ 2 := by
  constructor
  · intro h
    simp only [isOddPrime11881, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨hn3, _⟩, _⟩, hdiv⟩ := h
    have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    refine ⟨?_, by omega⟩
    by_cases h1 : n.Prime
    · exact h1
    · exfalso
      have hsq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) h1
      have hlt109 : n.minFac < 109 := by nlinarith
      have hmem : n.minFac ∈ smallPrimes107 := prime_mem_smallPrimes107 hlt109 hmf_prime
      rcases hdiv n.minFac hmem with heq | hmod
      · exact h1 (heq ▸ hmf_prime)
      · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · rintro ⟨hp, hne2⟩
    have hodd : n % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hne2
      · exact h
    simp only [isOddPrime11881, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨by have := hp.two_le; omega, hn⟩, hodd⟩, fun d hd ↦ ?_⟩
    have hd2 : 2 ≤ d := by
      simp only [smallPrimes107, List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases hdn : d = n
    · exact Or.inl hdn
    · refine Or.inr fun hmod ↦ ?_
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · omega
      · exact hdn h2

/-- Structurally recursive binary exponentiation `pow10Fuel fuel k = 10 ^ k` (for `k < 2 ^ fuel`),
reducing cleanly in kernel `decide` without hitting `exponentiation.threshold`. -/
def pow10Fuel : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, k =>
    if k == 0 then 1
    else
      let h := pow10Fuel fuel (k / 2)
      if k % 2 == 0 then h * h else 10 * (h * h)

private theorem pow10Fuel_eq : ∀ fuel k, k < 2 ^ fuel → pow10Fuel fuel k = 10 ^ k
  | 0, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; rfl
  | fuel + 1, k, hk => by
    unfold pow10Fuel
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hbeq0 : (k == 0) = false := beq_false_of_ne hk0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
      have hdiv_lt : k / 2 < 2 ^ fuel := by
        rw [pow_succ] at hk; omega
      have ih := pow10Fuel_eq fuel (k / 2) hdiv_lt
      change (if k % 2 == 0 then pow10Fuel fuel (k / 2) * pow10Fuel fuel (k / 2)
        else 10 * (pow10Fuel fuel (k / 2) * pow10Fuel fuel (k / 2))) = 10 ^ k
      rw [ih]
      by_cases hev : k % 2 = 0
      · simp only [hev, beq_self_eq_true, ↓reduceIte, ← pow_add]
        congr 1; omega
      · have hne : (k % 2 == 0) = false := beq_false_of_ne hev
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ← pow_add, ← pow_succ']
        congr 1; omega

/-- Odd primes `≤ M` (`M < 11881`) grouped into a `10 × 10 × 64` 3-level grid covering
all odd numbers `< 12800` (so every list length is `≤ 64`, avoiding `maxRecDepth`). -/
def oddPrimeGrid (M : ℕ) : List (List (List ℕ)) :=
  (List.range 10).map fun s ↦
    (List.range 10).map fun b ↦
      ((List.range 64).map fun i ↦ 1280 * s + 128 * b + 2 * i + 1).filter fun p ↦
        p ≤ M && isOddPrime11881 p

/-- Flattened list of all odd primes `≤ M`. -/
def oddPrimesUpTo (M : ℕ) : List ℕ :=
  (oddPrimeGrid M).flatten.flatten

/-- Grid-aggregated count of odd primes `≤ M`. -/
def oddPrimeCount (M : ℕ) : ℕ :=
  ((oddPrimeGrid M).map fun row ↦ (row.map List.length).sum).sum

/-- Grid-aggregated `10^8`-scaled reciprocal sum upper bound for odd primes `≤ M`. -/
def oddPrimeScaledSum (M : ℕ) : ℕ :=
  ((oddPrimeGrid M).map fun row ↦
    (row.map fun blk ↦ (blk.map fun p ↦ 100000000 / p + 1).sum).sum).sum

/-- Grid-aggregated product of all odd primes `≤ M`. -/
def oddPrimeProd (M : ℕ) : ℕ :=
  ((oddPrimeGrid M).map fun row ↦ (row.map List.prod).prod).prod

private theorem oddPrimesUpTo_length (M : ℕ) :
    (oddPrimesUpTo M).length = oddPrimeCount M := by
  unfold oddPrimesUpTo oddPrimeCount
  rw [List.length_flatten, List.map_flatten, List.sum_flatten, List.map_map]
  rfl

private theorem oddPrimesUpTo_prod (M : ℕ) :
    (oddPrimesUpTo M).prod = oddPrimeProd M := by
  unfold oddPrimesUpTo oddPrimeProd
  rw [List.prod_flatten, List.map_flatten, List.prod_flatten, List.map_map]
  rfl

private theorem oddPrimesUpTo_scaled (M : ℕ) :
    ((oddPrimesUpTo M).map fun p ↦ 100000000 / p + 1).sum = oddPrimeScaledSum M := by
  unfold oddPrimesUpTo oddPrimeScaledSum
  rw [List.map_flatten, List.sum_flatten, List.map_flatten, List.map_flatten,
    List.sum_flatten, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun row _ ↦ ?_)
  simp [List.map_map, Function.comp_def]

private theorem oddPrimesUpTo_nodup (M : ℕ) : (oddPrimesUpTo M).Nodup := by
  unfold oddPrimesUpTo oddPrimeGrid
  rw [List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro blk hblk
    rw [List.mem_flatten] at hblk
    obtain ⟨row, hrow, hblk⟩ := hblk
    rw [List.mem_map] at hrow
    obtain ⟨s, _, rfl⟩ := hrow
    rw [List.mem_map] at hblk
    obtain ⟨b, _, rfl⟩ := hblk
    refine List.Nodup.filter _ (List.Nodup.map ?_ List.nodup_range)
    intro i j hij; dsimp only at hij; omega
  · rw [List.pairwise_flatten]
    refine ⟨?_, ?_⟩
    · intro row hrow
      rw [List.mem_map] at hrow
      obtain ⟨s, _, rfl⟩ := hrow
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro b1 b2 _ _ hne x hx1 hx2
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨⟨i1, hi1, rfl⟩, _⟩ := hx1
      obtain ⟨⟨i2, hi2, heq⟩, _⟩ := hx2
      omega
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro s1 s2 _ _ hne blk1 hblk1 blk2 hblk2 x hx1 hx2
      rw [List.mem_map] at hblk1 hblk2
      obtain ⟨b1, hb1, rfl⟩ := hblk1
      obtain ⟨b2, hb2, rfl⟩ := hblk2
      rw [List.mem_range] at hb1 hb2
      simp only [List.mem_filter, List.mem_map, List.mem_range] at hx1 hx2
      obtain ⟨⟨i1, hi1, rfl⟩, _⟩ := hx1
      obtain ⟨⟨i2, hi2, heq⟩, _⟩ := hx2
      omega

private theorem mem_oddPrimesUpTo_iff {M : ℕ} (hM : M < 11881) (p : ℕ) :
    p ∈ oddPrimesUpTo M ↔ p ≤ M ∧ p.Prime ∧ p ≠ 2 := by
  unfold oddPrimesUpTo oddPrimeGrid
  rw [List.mem_flatten]
  constructor
  · rintro ⟨blk, hblk, hp⟩
    rw [List.mem_flatten] at hblk
    obtain ⟨row, hrow, hblk⟩ := hblk
    rw [List.mem_map] at hrow
    obtain ⟨s, _, rfl⟩ := hrow
    rw [List.mem_map] at hblk
    obtain ⟨b, _, rfl⟩ := hblk
    simp only [List.mem_filter, List.mem_map, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨_, hple, hpr⟩ := hp
    exact ⟨hple, (isOddPrime11881_iff (by omega)).mp hpr⟩
  · rintro ⟨hple, hpr, hne2⟩
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · exact absurd rfl hne2
      · exact h
    let s := p / 1280
    let b := (p % 1280) / 128
    refine ⟨((List.range 64).map fun i ↦ 1280 * s + 128 * b + 2 * i + 1).filter
      (fun q ↦ q ≤ M && isOddPrime11881 q), ?_, ?_⟩
    · rw [List.mem_flatten]
      refine ⟨(List.range 10).map (fun b' ↦
          ((List.range 64).map fun i ↦ 1280 * s + 128 * b' + 2 * i + 1).filter
            (fun q ↦ q ≤ M && isOddPrime11881 q)), ?_, ?_⟩
      · exact List.mem_map.mpr ⟨s, List.mem_range.mpr (by omega), rfl⟩
      · exact List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩
    · simp only [List.mem_filter, List.mem_map, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨(p % 128) / 2, by omega, by omega⟩, hple,
        (isOddPrime11881_iff (by omega)).mpr ⟨hpr, hne2⟩⟩

/-- For any set `S` of odd primes with `S.card ≤ oddPrimeCount M` (`1 ≤ M < 11881`),
`∑ p ∈ S, 1 / p ≤ oddPrimeScaledSum M / 10^8`. -/
theorem sum_recip_le_oddPrimeScaled {S : Finset ℕ} {M : ℕ}
    (hM1 : 1 ≤ M) (hM2 : M < 11881)
    (hprime : ∀ p ∈ S, p.Prime)
    (hne2 : ∀ p ∈ S, p ≠ 2)
    (hcard : S.card ≤ oddPrimeCount M) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ (oddPrimeScaledSum M : ℚ) / 100000000 := by
  have hPcard0 : (oddPrimesUpTo M).toFinset.card = oddPrimeCount M := by
    rw [List.toFinset_card_of_nodup (oddPrimesUpTo_nodup M), oddPrimesUpTo_length]
  have hPmem : ∀ p, p ∈ (oddPrimesUpTo M).toFinset ↔ p ≤ M ∧ p.Prime ∧ p ≠ 2 := fun p ↦ by
    rw [List.mem_toFinset, mem_oddPrimesUpTo_iff hM2]
  have hle_P : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤
      ∑ p ∈ (oddPrimesUpTo M).toFinset, (1 : ℚ) / (p : ℚ) := by
    generalize (oddPrimesUpTo M).toFinset = P at hPcard0 hPmem ⊢
    have hS_split : S = (S ∩ P) ∪ (S \ P) := (TwoCycleCert.finset_inter_union_sdiff S P).symm
    have hP_split : P = (S ∩ P) ∪ (P \ S) := by
      rw [Finset.inter_comm]; exact (TwoCycleCert.finset_inter_union_sdiff P S).symm
    have hdisj_S : Disjoint (S ∩ P) (S \ P) := TwoCycleCert.finset_disjoint_inter_sdiff S P
    have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
      rw [Finset.inter_comm]; exact TwoCycleCert.finset_disjoint_inter_sdiff P S
    have hcard_diff : (S \ P).card ≤ (P \ S).card := by
      have h1 : S.card = (S ∩ P).card + (S \ P).card := by
        rw [← Finset.card_union_of_disjoint hdisj_S, ← hS_split]
      have h2 : P.card = (S ∩ P).card + (P \ S).card := by
        rw [← Finset.card_union_of_disjoint hdisj_P, ← hP_split]
      omega
    have hMQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
    have hS_ub : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by
      calc
        ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ∑ _q ∈ S \ P, (1 : ℚ) / (M : ℚ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqS := (Finset.mem_sdiff.mp hq).1
          have hqP := (Finset.mem_sdiff.mp hq).2
          have hqgt : M < q := by
            by_contra hle
            exact hqP ((hPmem q).mpr ⟨by omega, hprime q hqS, hne2 q hqS⟩)
          exact one_div_le_one_div_of_le hMQ (by exact_mod_cast le_of_lt hqgt)
        _ = ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hP_lb : ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
      calc
        ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) = ∑ _p ∈ P \ S, (1 : ℚ) / (M : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have ⟨hple, hpp, _⟩ := (hPmem p).mp (Finset.mem_sdiff.mp hp).1
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpp.pos) (by exact_mod_cast hple)
    have hmid : ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) ≤
        ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff)
        (div_nonneg zero_le_one (le_of_lt hMQ))
    have hdiff_le : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) :=
      le_trans hS_ub (le_trans hmid hP_lb)
    calc
      ∑ p ∈ S, (1 : ℚ) / (p : ℚ)
        = ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) := by
          rw [← Finset.sum_union hdisj_S, ← hS_split]
      _ ≤ ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) :=
          add_le_add le_rfl hdiff_le
      _ = ∑ p ∈ P, (1 : ℚ) / (p : ℚ) := by
          rw [← Finset.sum_union hdisj_P, ← hP_split]
  refine le_trans hle_P ?_
  have heq : ∑ p ∈ (oddPrimesUpTo M).toFinset, ((100000000 / p + 1 : ℕ) : ℚ) =
      (oddPrimeScaledSum M : ℚ) := by
    rw [← Nat.cast_sum]
    refine congrArg (Nat.cast : ℕ → ℚ) ?_
    rw [← oddPrimesUpTo_scaled M]
    have hnd := oddPrimesUpTo_nodup M
    generalize oddPrimesUpTo M = L at hnd ⊢
    exact List.sum_toFinset (fun p ↦ 100000000 / p + 1) hnd
  generalize (oddPrimesUpTo M).toFinset = P at hPmem heq ⊢
  have hsum : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) ≤
      ∑ p ∈ P, (((100000000 / p + 1 : ℕ) : ℚ) / 100000000) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpp := ((hPmem p).mp hp).2.1
    have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hpp.pos
    rw [div_le_div_iff₀ hpQ (by norm_num)]
    have hnat : 100000000 < p * (100000000 / p + 1) := by
      have hdm := Nat.div_add_mod 100000000 p
      have hmod := Nat.mod_lt 100000000 hpp.pos
      nlinarith only [hdm, hmod]
    have hQ : (100000000 : ℚ) < (p : ℚ) * ((100000000 / p + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith only [hQ]
  refine le_trans hsum ?_
  rw [← Finset.sum_div, heq]

/-- Product lower bound for sets `S` of odd primes with `oddPrimeCount M ≤ S.card`. -/
theorem oddPrimeProd_le {S : Finset ℕ} {M : ℕ}
    (hM1 : 1 ≤ M) (hM2 : M < 11881)
    (hprime : ∀ p ∈ S, p.Prime)
    (hne2 : ∀ p ∈ S, p ≠ 2)
    (hcard : oddPrimeCount M ≤ S.card) :
    oddPrimeProd M ≤ ∏ p ∈ S, p := by
  have hPprod : oddPrimeProd M = ∏ p ∈ (oddPrimesUpTo M).toFinset, p := by
    rw [← oddPrimesUpTo_prod]
    simpa using (List.prod_toFinset id (oddPrimesUpTo_nodup M)).symm
  rw [hPprod]
  have hPcard0 : (oddPrimesUpTo M).toFinset.card = oddPrimeCount M := by
    rw [List.toFinset_card_of_nodup (oddPrimesUpTo_nodup M), oddPrimesUpTo_length]
  have hPmem : ∀ p, p ∈ (oddPrimesUpTo M).toFinset ↔ p ≤ M ∧ p.Prime ∧ p ≠ 2 := fun p ↦ by
    rw [List.mem_toFinset, mem_oddPrimesUpTo_iff hM2]
  generalize (oddPrimesUpTo M).toFinset = P at hPcard0 hPmem ⊢
  have hS_split : S = (S ∩ P) ∪ (S \ P) := (TwoCycleCert.finset_inter_union_sdiff S P).symm
  have hP_split : P = (S ∩ P) ∪ (P \ S) := by
    rw [Finset.inter_comm]; exact (TwoCycleCert.finset_inter_union_sdiff P S).symm
  have hdisj_S : Disjoint (S ∩ P) (S \ P) := TwoCycleCert.finset_disjoint_inter_sdiff S P
  have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
    rw [Finset.inter_comm]; exact TwoCycleCert.finset_disjoint_inter_sdiff P S
  have hcard_diff : (P \ S).card ≤ (S \ P).card := by
    have h1 : S.card = (S ∩ P).card + (S \ P).card := by
      rw [← Finset.card_union_of_disjoint hdisj_S, ← hS_split]
    have h2 : P.card = (S ∩ P).card + (P \ S).card := by
      rw [← Finset.card_union_of_disjoint hdisj_P, ← hP_split]
    omega
  have hP_ub : ∏ p ∈ P \ S, p ≤ M ^ (P \ S).card := by
    calc
      ∏ p ∈ P \ S, p ≤ ∏ _p ∈ P \ S, M := by
        refine Finset.prod_le_prod' fun p hp ↦ ?_
        exact ((hPmem p).mp (Finset.mem_sdiff.mp hp).1).1
      _ = M ^ (P \ S).card := Finset.prod_const M
  have hS_lb : M ^ (S \ P).card ≤ ∏ q ∈ S \ P, q := by
    calc
      M ^ (S \ P).card = ∏ _q ∈ S \ P, M := (Finset.prod_const M).symm
      _ ≤ ∏ q ∈ S \ P, q := by
        refine Finset.prod_le_prod' fun q hq ↦ ?_
        have hqS := (Finset.mem_sdiff.mp hq).1
        have hqP := (Finset.mem_sdiff.mp hq).2
        by_contra hlt
        exact hqP ((hPmem q).mpr ⟨by omega, hprime q hqS, hne2 q hqS⟩)
  have hpow : M ^ (P \ S).card ≤ M ^ (S \ P).card := Nat.pow_le_pow_right hM1 hcard_diff
  have hdiff : ∏ p ∈ P \ S, p ≤ ∏ q ∈ S \ P, q := le_trans hP_ub (le_trans hpow hS_lb)
  calc
    ∏ p ∈ P, p = (∏ p ∈ S ∩ P, p) * (∏ p ∈ P \ S, p) := by
      rw [← Finset.prod_union hdisj_P, ← hP_split]
    _ ≤ (∏ p ∈ S ∩ P, p) * (∏ q ∈ S \ P, q) := Nat.mul_le_mul_left _ hdiff
    _ = ∏ p ∈ S, p := by rw [← Finset.prod_union hdisj_S, ← hS_split]

-- Grid-aggregated kernel certificates for odd triprime (`M = 3853, 3863`)
-- and semiprime (`M = 11783, 11789`):
private theorem cert_odd_tri_cnt : oddPrimeCount 3853 = 534 := by decide
private theorem cert_odd_tri_sum : oddPrimeScaledSum 3853 ≤ 187499000 := by decide
private theorem cert_odd_tri_prod_cnt : oddPrimeCount 3863 = 535 := by decide
private theorem cert_odd_tri_prod_aux : pow10Fuel 12 1647 < oddPrimeProd 3863 := by decide
private theorem cert_odd_tri_prod : 10 ^ 1647 < oddPrimeProd 3863 :=
  pow10Fuel_eq 12 1647 (by decide) ▸ cert_odd_tri_prod_aux

private theorem cert_semi_cnt : oddPrimeCount 11783 = 1411 := by decide
private theorem cert_semi_sum : oddPrimeScaledSum 11783 ≤ 199999000 := by decide
private theorem cert_semi_prod_cnt : oddPrimeCount 11789 = 1412 := by decide
private theorem cert_semi_prod_aux : pow10Fuel 14 5040 < oddPrimeProd 11789 := by decide
private theorem cert_semi_prod : 10 ^ 5040 < oddPrimeProd 11789 :=
  pow10Fuel_eq 14 5040 (by decide) ▸ cert_semi_prod_aux

end SmallOmegaCert

/-! ### Theorem 5.9: Triprime `m = q₁ * q₂ * q₃` Universal Bounds -/

private theorem ten_pow_le {a b : ℕ} (h : a ≤ b) : 10 ^ a ≤ 10 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem card_eq_three_ordered {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ q1 q2 q3, q1 < q2 ∧ q2 < q3 ∧ S = {q1, q2, q3} := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let q1 := S.min' hne1
  have hq1_mem : q1 ∈ S := Finset.min'_mem S hne1
  let S2 := S.erase q1
  have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem hq1_mem, hcard]
  have hne2 : S2.Nonempty := Finset.card_pos.mp (by omega)
  let q2 := S2.min' hne2
  have hq2_mem2 : q2 ∈ S2 := Finset.min'_mem S2 hne2
  have hq2_mem : q2 ∈ S := (Finset.mem_erase.mp hq2_mem2).2
  have hq12 : q1 < q2 := lt_of_le_of_ne (Finset.min'_le S q2 hq2_mem)
    (Ne.symm (Finset.mem_erase.mp hq2_mem2).1)
  let S3 := S2.erase q2
  have hS3_card : S3.card = 1 := by rw [Finset.card_erase_of_mem hq2_mem2, hS2_card]
  obtain ⟨q3, hS3_eq⟩ := Finset.card_eq_one.mp hS3_card
  have hq3_mem3 : q3 ∈ S3 := by rw [hS3_eq]; simp
  have hq3_mem2 : q3 ∈ S2 := (Finset.mem_erase.mp hq3_mem3).2
  have hq23 : q2 < q3 := lt_of_le_of_ne (Finset.min'_le S2 q3 hq3_mem2)
    (Ne.symm (Finset.mem_erase.mp hq3_mem3).1)
  refine ⟨q1, q2, q3, hq12, hq23, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1 : x = q1
    · exact Or.inl h1
    · have hx2 : x ∈ S2 := Finset.mem_erase.mpr ⟨h1, hx⟩
      by_cases h2 : x = q2
      · exact Or.inr (Or.inl h2)
      · have hx3 : x ∈ S3 := Finset.mem_erase.mpr ⟨h2, hx2⟩
        rw [hS3_eq, Finset.mem_singleton] at hx3
        exact Or.inr (Or.inr hx3)
  · rintro (rfl | rfl | rfl)
    · exact hq1_mem
    · exact hq2_mem
    · exact (Finset.mem_erase.mp hq3_mem2).2

/-- **Theorem 5.9 (Universal Bounds for Triprime 2-Cycles `ω(m) = 3`):**
For every nontrivial 2-cycle `(n, m)` with `n < m` and `m.primeFactors.card = 3`:
1. **Unconditionally:** `67 ≤ n.primeFactors.card` and `10 ^ 137 < n`.
2. **Odd triprime case (`Odd m`):** `Odd n`, `n % 4 = 3`, `m % 4 = ω(n) % 4`,
   `535 ≤ n.primeFactors.card`, and `10 ^ 1647 < n`. -/
theorem two_cycle_triprime_bounds {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hlt : n < m) (hcard3 : m.primeFactors.card = 3) :
    (67 ≤ n.primeFactors.card ∧ 10 ^ 137 < n) ∧
    (Odd m → Odd n ∧ n % 4 = 3 ∧ m % 4 = n.primeFactors.card % 4 ∧
      535 ≤ n.primeFactors.card ∧ 10 ^ 1647 < n) := by
  have hne : n ≠ m := ne_of_lt hlt
  obtain ⟨hsq_n, hsq_m, hcop, hprod⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hn0 : n ≠ 0 := hsq_n.ne_zero
  have hm0 : m ≠ 0 := hsq_m.ne_zero
  obtain ⟨q1, q2, q3, hq12, hq23, hmf_eq⟩ := card_eq_three_ordered hcard3
  have hq1_p : q1.Prime := Nat.prime_of_mem_primeFactors (by rw [hmf_eq]; simp)
  have hq2_p : q2.Prime := Nat.prime_of_mem_primeFactors (by rw [hmf_eq]; simp)
  have hq3_p : q3.Prime := Nat.prime_of_mem_primeFactors (by rw [hmf_eq]; simp)
  have hm_eq : m = q1 * q2 * q3 := by
    have hrad := rad_eq_self_of_squarefree hm0 hsq_m
    unfold rad at hrad
    rw [hmf_eq, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton] at hrad
    linarith [hrad]
  have hLm_eq : ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) =
      (1 : ℚ) / q1 + (1 : ℚ) / q2 + (1 : ℚ) / q3 := by
    rw [hmf_eq, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    ring
  have hmax := two_cycle_max_gt hnm hmn hne
  have hm_gt : 296 * 10 ^ 54 < m := by rwa [max_eq_right (le_of_lt hlt)] at hmax
  have hq3_gt : 6 * 10 ^ 18 < q3 := by
    by_contra hle
    have hq3_le : q3 ≤ 6 * 10 ^ 18 := by omega
    have hq1_le : q1 ≤ 6 * 10 ^ 18 := by omega
    have hq2_le : q2 ≤ 6 * 10 ^ 18 := by omega
    have h1 : q1 * q2 ≤ (6 * 10 ^ 18) * (6 * 10 ^ 18) := Nat.mul_le_mul hq1_le hq2_le
    have h2 : q1 * q2 * q3 ≤ (6 * 10 ^ 18) * (6 * 10 ^ 18) * (6 * 10 ^ 18) :=
      Nat.mul_le_mul h1 hq3_le
    omega
  have hq3_inv : (1 : ℚ) / (q3 : ℚ) < (1 : ℚ) / 10 ^ 18 := by
    have h1 : (10 ^ 18 : ℚ) < (q3 : ℚ) := by exact_mod_cast (by omega : 10 ^ 18 < q3)
    exact one_div_lt_one_div_of_lt (by positivity) h1
  have hLn_pos : (0 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    have hne_pf : n.primeFactors.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, zero_mul] at hprod
      norm_num at hprod
    exact Finset.sum_pos (fun p hp ↦ one_div_pos.mpr
      (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos)) hne_pf
  have hLm_pos : (0 : ℚ) < ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) := by
    rw [hLm_eq]; positivity
  -- Helper: coprimality forbids `q ∈ m.primeFactors` from dividing `n`
  have hnot_mem : ∀ q ∈ m.primeFactors, q ∉ n.primeFactors := fun q hqm hqn ↦
    (Nat.prime_of_mem_primeFactors hqm).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqn)
        (Nat.dvd_of_mem_primeFactors hqm))
  have hnot_q1 : q1 ∉ n.primeFactors := hnot_mem q1 (by rw [hmf_eq]; simp)
  have hnot_q2 : q2 ∉ n.primeFactors := hnot_mem q2 (by rw [hmf_eq]; simp)
  -- Helper: from `L(m) < B`, deduce `1 / B < L(n)`
  have hinv_bound : ∀ {A B : ℚ}, 0 < A → 0 < B → A * B ≤ 1 →
      ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) < B →
      A < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    intro A B _ _ hAB hLmB
    nlinarith only [hprod, hLn_pos, hLm_pos, hAB, hLmB]
  -- Helper: `rad n = n` lets us bound `n` below by `∏ p ∈ n.primeFactors, p`
  have hn_prod_eq : ∏ p ∈ n.primeFactors, p = n := rad_eq_self_of_squarefree hn0 hsq_n
  -- Prove the odd-triprime part first
  have hodd_part : Odd m → Odd n ∧ n % 4 = 3 ∧ m % 4 = n.primeFactors.card % 4 ∧
      535 ≤ n.primeFactors.card ∧ 10 ^ 1647 < n := by
    intro hodd_m
    have hq1_ge3 : 3 ≤ q1 := by
      rcases hq1_p.eq_two_or_odd with rfl | _
      · exfalso
        have h2m : 2 ∣ m := by rw [hm_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 q2) q3
        obtain ⟨k, hk⟩ := hodd_m
        omega
      · have := hq1_p.two_le; omega
    have hq2_ge5 : 5 ≤ q2 := by
      have hne4 : q2 ≠ 4 := fun h ↦ by rw [h] at hq2_p; norm_num at hq2_p
      omega
    have hodd_n : Odd n := by
      have hmod2 := arithDeriv_odd_squarefree_mod_two hsq_m hodd_m
      rw [hmn, hcard3] at hmod2
      exact Nat.odd_iff.mpr (by omega)
    have hmod4 := (two_cycle_mod_four hnm hmn hne).1 hodd_n hodd_m
    rw [hcard3] at hmod4
    have hLm_lt : ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) < (100000 : ℚ) / 187499 := by
      rw [hLm_eq]
      have h1 : (1 : ℚ) / q1 ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq1_ge3)
      have h2 : (1 : ℚ) / q2 ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq2_ge5)
      linarith
    have hLn_gt : (187499 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) :=
      hinv_bound (by norm_num) (by norm_num) (by norm_num) hLm_lt
    have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      intro p hp h2; subst h2
      have h2n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := hodd_n
      omega
    have hcard535 : 535 ≤ n.primeFactors.card := by
      by_contra hlt535
      have hle := SmallOmegaCert.sum_recip_le_oddPrimeScaled (M := 3853)
        (by norm_num) (by norm_num)
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hne2
        (by rw [SmallOmegaCert.cert_odd_tri_cnt]; omega)
      have hcert : (SmallOmegaCert.oddPrimeScaledSum 3853 : ℚ) ≤ 187499000 := by
        exact_mod_cast SmallOmegaCert.cert_odd_tri_sum
      linarith
    have hprod_le := SmallOmegaCert.oddPrimeProd_le (M := 3863)
      (by norm_num) (by norm_num)
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hne2
      (by rw [SmallOmegaCert.cert_odd_tri_prod_cnt]; exact hcard535)
    rw [hn_prod_eq] at hprod_le
    exact ⟨hodd_n, by omega, hmod4.1, hcard535,
      lt_of_lt_of_le SmallOmegaCert.cert_odd_tri_prod hprod_le⟩
  -- Prove the universal `67 ≤ ω(n) ∧ 10^137 < n` by splitting on `(q1, q2)`
  have huniv : 67 ≤ n.primeFactors.card ∧ 10 ^ 137 < n := by
    by_cases hq1_2 : q1 = 2
    · subst hq1_2
      by_cases hq2_3 : q2 = 3
      · subst hq2_3
        have hLm_lt : ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) < (100000 : ℚ) / 119999 := by
          rw [hLm_eq]; norm_num at hq3_inv ⊢; linarith
        have hLn_gt : (119999 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) :=
          hinv_bound (by norm_num) (by norm_num) (by norm_num) hLm_lt
        have hskip : ∀ p ∈ n.primeFactors, p ∉ ([2, 3] : List ℕ) := by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h ↦ hnot_q1 (h ▸ hp), fun h ↦ hnot_q2 (h ▸ hp)⟩
        have hcard67 : 67 ≤ n.primeFactors.card := by
          by_contra hlt67
          have hle := SmallOmegaCert.sum_recip_le_scaledSkip (M := 337) (skip := [2, 3])
            (by norm_num) (by norm_num)
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hskip
            (by rw [SmallOmegaCert.cert_tri_23_len]; omega)
          have hcert : (SmallOmegaCert.scaledSkip 337 [2, 3] : ℚ) ≤ 11999900 := by
            exact_mod_cast SmallOmegaCert.cert_tri_23_sum
          linarith
        have hprod_le := SmallOmegaCert.prod_primesSkip_le (M := 347) (skip := [2, 3])
          (by norm_num) (by norm_num)
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hskip
          (by rw [SmallOmegaCert.cert_tri_23_prod_len]; exact hcard67)
        rw [hn_prod_eq] at hprod_le
        exact ⟨hcard67, lt_of_lt_of_le SmallOmegaCert.cert_tri_23_prod hprod_le⟩
      · by_cases hq2_5 : q2 = 5
        · subst hq2_5
          have hLm_lt : ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) < (100000 : ℚ) / 142857 := by
            rw [hLm_eq]; norm_num at hq3_inv ⊢; linarith
          have hLn_gt : (142857 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) :=
            hinv_bound (by norm_num) (by norm_num) (by norm_num) hLm_lt
          have hskip : ∀ p ∈ n.primeFactors, p ∉ ([2, 5] : List ℕ) := by
            intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
            exact ⟨fun h ↦ hnot_q1 (h ▸ hp), fun h ↦ hnot_q2 (h ▸ hp)⟩
          have hcard111 : 111 ≤ n.primeFactors.card := by
            by_contra hlt111
            have hle := SmallOmegaCert.sum_recip_le_scaledSkip (M := 613) (skip := [2, 5])
              (by norm_num) (by norm_num)
              (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hskip
              (by rw [SmallOmegaCert.cert_tri_25_len]; omega)
            have hcert : (SmallOmegaCert.scaledSkip 613 [2, 5] : ℚ) ≤ 14285700 := by
              exact_mod_cast SmallOmegaCert.cert_tri_25_sum
            linarith
          have hprod_le := SmallOmegaCert.prod_primesSkip_le (M := 617) (skip := [2, 5])
            (by norm_num) (by norm_num)
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hskip
            (by rw [SmallOmegaCert.cert_tri_25_prod_len]; exact hcard111)
          rw [hn_prod_eq] at hprod_le
          have h10 : 10 ^ 137 ≤ 10 ^ 254 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          exact ⟨by omega,
            lt_of_le_of_lt h10 (lt_of_lt_of_le SmallOmegaCert.cert_tri_25_prod hprod_le)⟩
        · have hq2_ge7 : 7 ≤ q2 := by
            have hne4 : q2 ≠ 4 := fun h ↦ by rw [h] at hq2_p; norm_num at hq2_p
            have hne6 : q2 ≠ 6 := fun h ↦ by rw [h] at hq2_p; norm_num at hq2_p
            omega
          have hLm_lt : ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ) < (100000 : ℚ) / 155555 := by
            rw [hLm_eq]
            have h2 : (1 : ℚ) / q2 ≤ 1 / 7 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq2_ge7)
            norm_num at hq3_inv h2 ⊢
            linarith
          have hLn_gt : (155555 : ℚ) / 100000 < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) :=
            hinv_bound (by norm_num) (by norm_num) (by norm_num) hLm_lt
          have hskip : ∀ p ∈ n.primeFactors, p ∉ ([2] : List ℕ) := by
            intro p hp; simp only [List.mem_singleton]
            exact fun h ↦ hnot_q1 (h ▸ hp)
          have hcard76 : 76 ≤ n.primeFactors.card := by
            by_contra hlt76
            have hle := SmallOmegaCert.sum_recip_le_scaledSkip (M := 383) (skip := [2])
              (by norm_num) (by norm_num)
              (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hskip
              (by rw [SmallOmegaCert.cert_tri_2ge7_len]; omega)
            have hcert : (SmallOmegaCert.scaledSkip 383 [2] : ℚ) ≤ 15555500 := by
              exact_mod_cast SmallOmegaCert.cert_tri_2ge7_sum
            linarith
          have hprod_le := SmallOmegaCert.prod_primesSkip_le (M := 389) (skip := [2])
            (by norm_num) (by norm_num)
            (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hskip
            (by rw [SmallOmegaCert.cert_tri_2ge7_prod_len]; exact hcard76)
          rw [hn_prod_eq] at hprod_le
          have h10 : 10 ^ 137 ≤ 10 ^ 158 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          exact ⟨by omega,
            lt_of_le_of_lt h10 (lt_of_lt_of_le SmallOmegaCert.cert_tri_2ge7_prod hprod_le)⟩
    · -- `q1 ≥ 3`, so `m` is odd and `hodd_part` already gives `535 ≤ ω(n)` and `10^1647 < n`
      have hodd_m : Odd m := by
        have h1 : Odd q1 := hq1_p.odd_of_ne_two hq1_2
        have h2 : Odd q2 := hq2_p.odd_of_ne_two (by have := hq1_p.two_le; omega)
        have h3 : Odd q3 := hq3_p.odd_of_ne_two (by have := hq1_p.two_le; omega)
        rw [hm_eq]
        exact (h1.mul h2).mul h3
      obtain ⟨_, _, _, hcard535, h1647⟩ := hodd_part hodd_m
      have h10 : 10 ^ 137 ≤ 10 ^ 1647 := ten_pow_le (by omega)
      exact ⟨by omega, lt_of_le_of_lt h10 h1647⟩
  exact ⟨huniv, hodd_part⟩

/-! ### Theorem 5.10: Semiprime `ω(m) = 2` Mega-Bounds (`ω(n) ≥ 1412`, `n > 10^5040`) -/

private theorem card_eq_two_ordered {S : Finset ℕ} (hcard : S.card = 2) :
    ∃ q1 q2, q1 < q2 ∧ S = {q1, q2} := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let q1 := S.min' hne1
  have hq1_mem : q1 ∈ S := Finset.min'_mem S hne1
  let S2 := S.erase q1
  have hS2_card : S2.card = 1 := by rw [Finset.card_erase_of_mem hq1_mem, hcard]
  obtain ⟨q2, hS2_eq⟩ := Finset.card_eq_one.mp hS2_card
  have hq2_mem2 : q2 ∈ S2 := by rw [hS2_eq]; simp
  have hq2_mem : q2 ∈ S := (Finset.mem_erase.mp hq2_mem2).2
  have hq12 : q1 < q2 := lt_of_le_of_ne (Finset.min'_le S q2 hq2_mem)
    (Ne.symm (Finset.mem_erase.mp hq2_mem2).1)
  refine ⟨q1, q2, hq12, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1 : x = q1
    · exact Or.inl h1
    · have hx2 : x ∈ S2 := Finset.mem_erase.mpr ⟨h1, hx⟩
      rw [hS2_eq, Finset.mem_singleton] at hx2
      exact Or.inr hx2
  · rintro (rfl | rfl)
    · exact hq1_mem
    · exact hq2_mem

/-- **Theorem 5.10 (Semiprime 2-Cycle Mega-Bounds `ω(m) = 2`):**
For every nontrivial 2-cycle `(n, m)` with `n < m` and `m.primeFactors.card = 2`:
1. `1412 ≤ n.primeFactors.card` (and `1413 ≤ n.primeFactors.card` whenever `Odd m`).
2. `10 ^ 5040 < n`. -/
theorem two_cycle_semiprime_omega_and_size {n m : ℕ} (hnm : arithDeriv n = m)
    (hmn : arithDeriv m = n) (hlt : n < m) (hcard2 : m.primeFactors.card = 2) :
    1412 ≤ n.primeFactors.card ∧ (Odd m → 1413 ≤ n.primeFactors.card) ∧ 10 ^ 5040 < n := by
  have hne : n ≠ m := ne_of_lt hlt
  obtain ⟨hsq_n, hsq_m, _, _⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hn0 : n ≠ 0 := hsq_n.ne_zero
  have hm0 : m ≠ 0 := hsq_m.ne_zero
  obtain ⟨q1, q2, hq12, hmf_eq⟩ := card_eq_two_ordered hcard2
  have hq1_p : q1.Prime := Nat.prime_of_mem_primeFactors (by rw [hmf_eq]; simp)
  have hq2_p : q2.Prime := Nat.prime_of_mem_primeFactors (by rw [hmf_eq]; simp)
  have hm_eq : m = q1 * q2 := by
    have hrad := rad_eq_self_of_squarefree hm0 hsq_m
    unfold rad at hrad
    rw [hmf_eq, Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hrad
    exact hrad.symm
  subst hm_eq
  obtain ⟨_, _, hcase3, hunified⟩ := two_cycle_semiprime_giuga hq1_p hq2_p hq12 hnm hmn hne
  let S := n.primeFactors.erase 2
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hS_ne2 : ∀ p ∈ S, p ≠ 2 := fun p hp ↦ (Finset.mem_erase.mp hp).1
  have hS_card : 1412 ≤ S.card := by
    by_contra hlt1412
    have hle := SmallOmegaCert.sum_recip_le_oddPrimeScaled (M := 11783)
      (by norm_num) (by norm_num) hS_prime hS_ne2
      (by rw [SmallOmegaCert.cert_semi_cnt]; omega)
    have hcert : (SmallOmegaCert.oddPrimeScaledSum 11783 : ℚ) ≤ 199999000 := by
      exact_mod_cast SmallOmegaCert.cert_semi_sum
    linarith
  have hprod_S : SmallOmegaCert.oddPrimeProd 11789 ≤ ∏ p ∈ S, p :=
    SmallOmegaCert.oddPrimeProd_le (M := 11789) (by norm_num) (by norm_num) hS_prime hS_ne2
      (by rw [SmallOmegaCert.cert_semi_prod_cnt]; exact hS_card)
  have hS_prod_le_n : ∏ p ∈ S, p ≤ n := by
    have hrad : ∏ p ∈ n.primeFactors, p = n := rad_eq_self_of_squarefree hn0 hsq_n
    rw [← hrad]
    by_cases h2mem : 2 ∈ n.primeFactors
    · have hmul := Finset.mul_prod_erase n.primeFactors id h2mem
      dsimp only [id, S] at hmul ⊢
      have hpos : 0 < ∏ p ∈ n.primeFactors.erase 2, p :=
        Finset.prod_pos fun p hp ↦ (hS_prime p hp).pos
      omega
    · simp only [S, Finset.erase_eq_of_notMem h2mem, le_refl]
  have hcard_le : S.card ≤ n.primeFactors.card := Finset.card_le_card (Finset.erase_subset 2 _)
  have hodd_m : Odd (q1 * q2) → 1413 ≤ n.primeFactors.card := by
    intro hodd
    have hq1_ge3 : 3 ≤ q1 := by
      rcases hq1_p.eq_two_or_odd with rfl | _
      · exfalso; obtain ⟨k, hk⟩ := hodd; omega
      · have := hq1_p.two_le; omega
    have h2n : 2 ∣ n := (hcase3 hq1_ge3).1
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
    have hcard_er : S.card = n.primeFactors.card - 1 := Finset.card_erase_of_mem h2mem
    have hpos_card : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2mem⟩
    omega
  exact ⟨le_trans hS_card hcard_le, hodd_m,
    lt_of_lt_of_le SmallOmegaCert.cert_semi_prod (le_trans hprod_S hS_prod_le_n)⟩

end LeanLab.A003415
