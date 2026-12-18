import LeanLab.A003415.ArithmeticDerivative

/-!
# Layer 0 & Stage 2: Valuations, Logarithmic Derivative, and Reduced Cycles

This file formalizes the unconditional structural results on nontrivial cycles of the
arithmetic derivative (OEIS A003415):

* **L0.3 (U–Å Theorem 4):** `p ^ p ∣ n` with `p ^ p < n` implies `n + k ≤ arithDeriv^[k] n`,
  so no element of a nontrivial cycle is divisible by `p ^ p`.
* **L0.4 (U–Å Theorem 5):** If `0 < v_p(n) < p`, then `v_p(n') = v_p(n) - 1`.
  Consequently, in a `k`-cycle, `v_p(n_i) < min p k`.
* **L0.5 & L0.6:** Radical–excess factorization `n' = u * B(n)` with `Nat.Coprime (B n) n`,
  and the Full-Support Exclusion Lemma.
* **L0.7, L0.11, L0.12:** The logarithmic derivative `logAd : ℕ → ℚ`, complete-additivity
  balance along cycles, multiplicative balance `∏ L(n_i) = 1`, strict AM-GM `∑ L(n_i) > k`,
  and the sharpened run-average inequality `∑_{p ∈ S} c_max(p) / p > 2`.
* **Stage 2 (`ReducedCycle`):** Reduction of any counterexample to `no_nontrivial_cycles`
  to a minimal-period reduced cycle satisfying (C0)–(C4).
-/

namespace LeanLab.A003415

/-! ### Helper lemmas on `arithDeriv` -/

/-- If `n ≥ 2`, then `arithDeriv n > 0`. -/
theorem arithDeriv_pos {n : ℕ} (hn : 2 ≤ n) : 0 < arithDeriv n := by
  by_contra h
  have h0 : arithDeriv n = 0 := by omega
  have := le_one_of_arithDeriv_eq_zero h0
  omega

/-- Generalized Leibniz rule for finite products. -/
theorem arithDeriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    arithDeriv (∏ i ∈ s, f i) =
      ∑ i ∈ s, arithDeriv (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp [arithDeriv_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, arithDeriv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

/-- Closed form of `arithDeriv n` as a sum over `n.primeFactors`. -/
theorem arithDeriv_eq_sum_primeFactors (n : ℕ) :
    arithDeriv n = ∑ p ∈ n.primeFactors, n.factorization p * (n / p) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [arithDeriv]
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  conv_lhs => rw [← hprod]
  rw [arithDeriv_prod]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hdiv : p ^ (n.factorization p - 1) * ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q =
      n / p := by
    apply Nat.eq_of_mul_eq_mul_left hp_prime.pos
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp), ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hpos,
      Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hp, hprod]
  rw [arithDeriv_prime_pow hp_prime, mul_assoc, hdiv]

/-! ### L0.3: Divergence of multiples of `p ^ p` (U–Å Theorem 4) -/

/-- If `p ^ p ∣ n` and `p ^ p < n` with `p` prime, then `n < arithDeriv n`. -/
theorem lt_arithDeriv_of_prime_pow_self_dvd {p n : ℕ} (hp : p.Prime)
    (hdvd : p ^ p ∣ n) (hlt : p ^ p < n) : n < arithDeriv n := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 2 ≤ m := by
    by_contra hm
    have h1 : m ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;> simp at hlt
  rw [arithDeriv_mul, arithDeriv_prime_pow_self hp]
  have hpos : 0 < p ^ p * arithDeriv m :=
    Nat.mul_pos (pow_pos hp.pos p) (arithDeriv_pos hm)
  omega

/-- If `p ^ p ∣ n` with `p` prime, then `p ^ p ∣ arithDeriv n`. -/
theorem prime_pow_self_dvd_arithDeriv {p n : ℕ} (hp : p.Prime) (hdvd : p ^ p ∣ n) :
    p ^ p ∣ arithDeriv n := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [arithDeriv_mul, arithDeriv_prime_pow_self hp, ← mul_add]
  exact dvd_mul_right _ _

/-- **U–Å Theorem 4 (L0.3):** If `p ^ p ∣ n` and `p ^ p < n`, then
`n + k ≤ arithDeriv^[k] n` for all `k`. -/
theorem add_le_iterate_arithDeriv_of_prime_pow_self_dvd {p n : ℕ} (hp : p.Prime)
    (hdvd : p ^ p ∣ n) (hlt : p ^ p < n) :
    ∀ k, p ^ p ∣ arithDeriv^[k] n ∧ n + k ≤ arithDeriv^[k] n
  | 0 => ⟨hdvd, le_rfl⟩
  | k + 1 => by
    obtain ⟨hd, hle⟩ := add_le_iterate_arithDeriv_of_prime_pow_self_dvd hp hdvd hlt k
    rw [Function.iterate_succ_apply']
    have hlt' : p ^ p < arithDeriv^[k] n := lt_of_lt_of_le hlt (le_trans (Nat.le_add_right n k) hle)
    exact ⟨prime_pow_self_dvd_arithDeriv hp hd,
      by have := lt_arithDeriv_of_prime_pow_self_dvd hp hd hlt'; omega⟩

/-- No non-fixed periodic point is divisible by `p ^ p` for any prime `p`. -/
theorem not_prime_pow_self_dvd_of_periodic {n k p : ℕ} (hk : 0 < k)
    (hper : arithDeriv^[k] n = n) (hne : arithDeriv n ≠ n) (hp : p.Prime) :
    ¬ p ^ p ∣ n := by
  intro hdvd
  have hne_pp : n ≠ p ^ p := by
    rintro rfl
    exact hne (arithDeriv_prime_pow_self hp)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne arithDeriv_zero
  have hle : p ^ p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
  have hlt : p ^ p < n := lt_of_le_of_ne hle hne_pp.symm
  have hgrow := (add_le_iterate_arithDeriv_of_prime_pow_self_dvd hp hdvd hlt k).2
  omega

/-- Every non-fixed periodic point satisfies `n.factorization p < p` for every prime `p`. -/
theorem factorization_lt_of_periodic {n k p : ℕ} (hk : 0 < k)
    (hper : arithDeriv^[k] n = n) (hne : arithDeriv n ≠ n) (hp : p.Prime) :
    n.factorization p < p := by
  by_contra h
  have hle : p ≤ n.factorization p := by omega
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hne arithDeriv_zero
  have hdvd : p ^ p ∣ n :=
    dvd_trans (pow_dvd_pow p hle) (Nat.ordProj_dvd n p)
  exact not_prime_pow_self_dvd_of_periodic hk hper hne hp hdvd

/-! ### L0.4: Valuation descent (U–Å Theorem 5) -/

/-- **U–Å Theorem 5 (L0.4):** If `p` is prime and `0 < n.factorization p < p`, then
`(arithDeriv n).factorization p = n.factorization p - 1`. -/
theorem factorization_arithDeriv_of_lt {n p : ℕ} (hp : p.Prime)
    (hpos : 0 < n.factorization p) (hlt : n.factorization p < p) :
    (arithDeriv n).factorization p = n.factorization p - 1 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hpos
  set a := n.factorization p
  obtain ⟨m, hpm, hnm⟩ : ∃ m, ¬ p ∣ m ∧ n = p ^ a * m := by
    refine ⟨n / p ^ a, ?_, (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm⟩
    exact Nat.not_dvd_ordCompl hp hn0
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hnm
    exact hn0 hnm
  have hderiv : arithDeriv n = p ^ (a - 1) * (a * m + p * arithDeriv m) := by
    rw [hnm, arithDeriv_mul, arithDeriv_prime_pow hp]
    have hpow : p ^ a = p ^ (a - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hpos]
    conv_lhs => rw [hpow]
    ring
  have hnotdvd : ¬ p ∣ (a * m + p * arithDeriv m) := by
    intro hd
    have h1 : p ∣ a * m := (Nat.dvd_add_left (dvd_mul_right p _)).mp hd
    rcases hp.dvd_mul.mp h1 with hpa | hpm'
    · exact absurd (Nat.le_of_dvd hpos hpa) (by omega)
    · exact hpm hpm'
  have hfac_pos : a * m + p * arithDeriv m ≠ 0 := by
    intro h0
    exact hnotdvd (h0 ▸ dvd_zero p)
  rw [hderiv, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hfac_pos, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnotdvd, add_zero]

/-! ### L0.5 & L0.6: Radical–excess factorization and Full-Support Exclusion -/

/-- The radical of `n`: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- The powerful excess `u = n / rad(n)`. -/
def excess (n : ℕ) : ℕ :=
  n / rad n

/-- The coprime numerator factor `B(n) = arithDeriv n / excess n = ∑_{p ∣ n} v_p(n) (rad n / p)`. -/
def Bfactor (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (rad n / p)

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_dvd {n : ℕ} (hn : n ≠ 0) : rad n ∣ n := by
  unfold rad
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hprod]
  refine Finset.prod_dvd_prod_of_dvd (f := id) (g := fun p ↦ p ^ n.factorization p) fun p hp ↦ ?_
  have hpos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  simpa using pow_dvd_pow p hpos

theorem excess_mul_rad {n : ℕ} (hn : n ≠ 0) : excess n * rad n = n :=
  Nat.div_mul_cancel (rad_dvd hn)

theorem excess_pos {n : ℕ} (hn : 0 < n) : 0 < excess n :=
  Nat.div_pos (Nat.le_of_dvd hn (rad_dvd hn.ne')) (rad_pos n)

/-- **L0.5 (Factorization):** For `n ≠ 0`, `arithDeriv n = excess n * Bfactor n`. -/
theorem arithDeriv_eq_excess_mul_Bfactor {n : ℕ} (hn : n ≠ 0) :
    arithDeriv n = excess n * Bfactor n := by
  rw [arithDeriv_eq_sum_primeFactors, Bfactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_dvd_rad : p ∣ rad n := Finset.dvd_prod_of_mem _ hp
  calc
    n.factorization p * (n / p)
      = n.factorization p * (excess n * rad n / p) := by rw [excess_mul_rad hn]
    _ = n.factorization p * (excess n * (rad n / p)) := by
        rw [Nat.mul_div_assoc _ hp_dvd_rad]
    _ = excess n * (n.factorization p * (rad n / p)) := by ring

/-- **L0.5 (Coprimality):** If `∀ p ∈ n.primeFactors, n.factorization p < p`, then
`Nat.Coprime (Bfactor n) n`. -/
theorem coprime_Bfactor_self {n : ℕ} (hn : n ≠ 0)
    (hlt : ∀ p ∈ n.primeFactors, n.factorization p < p) :
    Nat.Coprime (Bfactor n) n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne
  have hqB : q ∣ Bfactor n := dvd_trans hqdvd (Nat.gcd_dvd_left _ _)
  have hqn : q ∣ n := dvd_trans hqdvd (Nat.gcd_dvd_right _ _)
  have hq_mem : q ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn).2 ⟨hq, hqn⟩
  have hq_rest : q ∣ ∑ p ∈ n.primeFactors.erase q, n.factorization p * (rad n / p) := by
    refine Finset.dvd_sum fun p hp ↦ ?_
    have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
    have hq_dvd_div : q ∣ rad n / p := by
      have hprod : rad n / p = ∏ r ∈ n.primeFactors.erase p, r := by
        have hmul : rad n = p * ∏ r ∈ n.primeFactors.erase p, r :=
          (Finset.mul_prod_erase n.primeFactors id hp_mem).symm
        rw [hmul, Nat.mul_div_cancel_left _ (Nat.prime_of_mem_primeFactors hp_mem).pos]
      rw [hprod]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hp_ne.symm, hq_mem⟩)
    exact dvd_mul_of_dvd_right hq_dvd_div _
  have hsplit : Bfactor n = n.factorization q * (rad n / q) +
      ∑ p ∈ n.primeFactors.erase q, n.factorization p * (rad n / p) :=
    (Finset.add_sum_erase n.primeFactors _ hq_mem).symm
  have hq_term : q ∣ n.factorization q * (rad n / q) :=
    (Nat.dvd_add_left hq_rest).mp (hsplit ▸ hqB)
  rcases hq.dvd_mul.mp hq_term with hqv | hqdiv
  · have hpos : 0 < n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hq_mem)
    exact absurd (Nat.le_of_dvd hpos hqv) (by have := hlt q hq_mem; omega)
  · have hprod : rad n / q = ∏ r ∈ n.primeFactors.erase q, r := by
      have hmul : rad n = q * ∏ r ∈ n.primeFactors.erase q, r :=
        (Finset.mul_prod_erase n.primeFactors id hq_mem).symm
      rw [hmul, Nat.mul_div_cancel_left _ hq.pos]
    rw [hprod] at hqdiv
    obtain ⟨r, hr_mem, hqr⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqdiv
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr_mem).2
    have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr_prime).mp hqr
    exact (Finset.mem_erase.mp hr_mem).1 hreq.symm

/-- For composite `n`, `2 ≤ Bfactor n`. -/
theorem two_le_Bfactor {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) : 2 ≤ Bfactor n := by
  have hn0 : n ≠ 0 := by omega
  by_cases hcard : n.primeFactors.card = 1
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    have hp_mem : p ∈ n.primeFactors := by rw [hp]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hrad : rad n = p := by simp [rad, hp]
    have hB : Bfactor n = n.factorization p := by
      simp [Bfactor, hp, hrad, Nat.div_self hp_prime.pos]
    rw [hB]
    have heq : n = p ^ n.factorization p := by
      have := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hp, Finset.prod_singleton] at this
      exact this.symm
    by_contra hlt
    have hle1 : n.factorization p ≤ 1 := by omega
    have hpos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
    have h1 : n.factorization p = 1 := by omega
    rw [h1, pow_one] at heq
    exact hnp (heq ▸ hp_prime)
  · have hpos_card : 0 < n.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    have hge2 : 2 ≤ n.primeFactors.card := by omega
    have hsum : n.primeFactors.card ≤ Bfactor n := by
      rw [Bfactor, Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h1 : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have h2 : 1 ≤ rad n / p :=
        Nat.div_pos (Nat.le_of_dvd (rad_pos n) (Finset.dvd_prod_of_mem _ hp))
          (Nat.prime_of_mem_primeFactors hp).pos
      exact Nat.mul_pos h1 h2
    omega

/-- **L0.6 (Full-Support Exclusion Lemma):** If `n ≥ 2` is composite and
`∀ p ∈ n.primeFactors, n.factorization p < p`, then `arithDeriv n` has a prime factor
not dividing `n`. -/
theorem exists_prime_dvd_arithDeriv_not_dvd {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hlt : ∀ p ∈ n.primeFactors, n.factorization p < p) :
    ∃ q, q.Prime ∧ q ∣ arithDeriv n ∧ ¬ q ∣ n := by
  have hn0 : n ≠ 0 := by omega
  have hB2 : 2 ≤ Bfactor n := two_le_Bfactor hn hnp
  obtain ⟨q, hq, hqB⟩ := Nat.exists_prime_and_dvd (by omega : Bfactor n ≠ 1)
  refine ⟨q, hq, ?_, ?_⟩
  · rw [arithDeriv_eq_excess_mul_Bfactor hn0]
    exact dvd_mul_of_dvd_right hqB _
  · intro hqn
    have hcop := coprime_Bfactor_self hn0 hlt
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqB hqn)

/-! ### L0.7 & L0.11: Logarithmic arithmetic derivative `logAd : ℕ → ℚ` -/

/-- The logarithmic arithmetic derivative `L(n) = n' / n = ∑_{p ∣ n} v_p(n) / p` in `ℚ`. -/
noncomputable def logAd (n : ℕ) : ℚ :=
  (arithDeriv n : ℚ) / (n : ℚ)

theorem logAd_eq_sum {n : ℕ} (hn : n ≠ 0) :
    logAd n = ∑ p ∈ n.primeFactors, (n.factorization p : ℚ) / (p : ℚ) := by
  unfold logAd
  rw [arithDeriv_eq_sum_primeFactors]
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [div_eq_iff hnQ, Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  rw [div_mul_eq_mul_div, eq_div_iff hpQ]
  have hmul : n / p * p = n := Nat.div_mul_cancel hp_dvd
  have hmulQ : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by exact_mod_cast hmul
  calc
    (n.factorization p : ℚ) * (n / p : ℕ) * (p : ℚ)
      = (n.factorization p : ℚ) * ((n / p : ℕ) * (p : ℚ)) := by ring
    _ = (n.factorization p : ℚ) * (n : ℚ) := by rw [hmulQ]

theorem logAd_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logAd n := by
  unfold logAd
  exact div_pos (Nat.cast_pos.mpr (arithDeriv_pos hn)) (Nat.cast_pos.mpr (by omega))

theorem logAd_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    logAd (m * n) = logAd m + logAd n := by
  unfold logAd
  rw [arithDeriv_mul]
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp

theorem Bfactor_eq_rad_mul_logAd {n : ℕ} (hn : n ≠ 0) :
    (Bfactor n : ℚ) = (rad n : ℚ) * logAd n := by
  unfold logAd
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have heQ : (excess n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (excess_pos (Nat.pos_of_ne_zero hn)).ne'
  have h1 : (arithDeriv n : ℚ) = (excess n : ℚ) * (Bfactor n : ℚ) := by
    exact_mod_cast arithDeriv_eq_excess_mul_Bfactor hn
  have h2 : (excess n : ℚ) * (rad n : ℚ) = (n : ℚ) := by
    exact_mod_cast excess_mul_rad hn
  rw [mul_div_assoc', eq_div_iff hnQ, ← h2, h1]
  ring

/-! ### Stage 2: Minimal-period `ReducedCycle` and cyclic invariants (C0)–(C4) -/

/-- A minimal-period nontrivial cycle of the arithmetic derivative, together with its
unconditional invariants (C0)–(C2). -/
structure ReducedCycle where
  /-- Cycle length `k ≥ 2`. -/
  k : ℕ
  /-- Cycle length is at least `2`. -/
  hk : 2 ≤ k
  /-- The `i`-th element of the cycle (indexed modulo `k`). -/
  seq : ℕ → ℕ
  /-- Periodicity `seq (i + k) = seq i`. -/
  periodic : ∀ i, seq (i + k) = seq i
  /-- Step relation `seq (i + 1) = arithDeriv (seq i)`. -/
  step : ∀ i, seq (i + 1) = arithDeriv (seq i)
  /-- Every element is at least `2`. -/
  ge_two : ∀ i, 2 ≤ seq i
  /-- Every element is composite (not prime). -/
  not_prime : ∀ i, ¬ (seq i).Prime
  /-- No element is a fixed point. -/
  not_fixed : ∀ i, arithDeriv (seq i) ≠ seq i
  /-- Elements within one period are pairwise distinct. -/
  distinct : ∀ i j, i < k → j < k → seq i = seq j → i = j

namespace ReducedCycle

variable (C : ReducedCycle)

theorem pos (i : ℕ) : 0 < C.seq i := by
  have := C.ge_two i; omega

theorem ne_zero (i : ℕ) : C.seq i ≠ 0 := (C.pos i).ne'

theorem iterate_eq (i m : ℕ) : arithDeriv^[m] (C.seq i) = C.seq (i + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, ← C.step, add_assoc]

theorem iterate_k (i : ℕ) : arithDeriv^[C.k] (C.seq i) = C.seq i := by
  rw [C.iterate_eq, C.periodic]

/-- **(C1) Valuation cap:** `v_p(seq i) < p` for every prime `p`. -/
theorem factorization_lt_prime (i : ℕ) {p : ℕ} (hp : p.Prime) :
    (C.seq i).factorization p < p :=
  factorization_lt_of_periodic (by have := C.hk; omega) (C.iterate_k i) (C.not_fixed i) hp

/-- **(C1) Deterministic valuation descent:** positive valuations strictly drop by `1`. -/
theorem factorization_succ (i : ℕ) {p : ℕ} (hp : p.Prime)
    (hpos : 0 < (C.seq i).factorization p) :
    (C.seq (i + 1)).factorization p = (C.seq i).factorization p - 1 := by
  rw [C.step]
  exact factorization_arithDeriv_of_lt hp hpos (C.factorization_lt_prime i hp)

/-- **(C1) Period cap:** `v_p(seq i) < k` for every prime `p`. -/
theorem factorization_lt_period (i : ℕ) {p : ℕ} (hp : p.Prime) :
    (C.seq i).factorization p < C.k := by
  by_contra h
  have hge : C.k ≤ (C.seq i).factorization p := by omega
  have hdrop : ∀ m ≤ C.k, (C.seq (i + m)).factorization p = (C.seq i).factorization p - m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m ≤ C.k := by omega
      have hpos : 0 < (C.seq (i + m)).factorization p := by
        rw [ih hm']; omega
      rw [← add_assoc, C.factorization_succ (i + m) hp hpos, ih hm']
      omega
  have h1 := hdrop C.k le_rfl
  rw [C.periodic] at h1
  have hk0 : 0 < C.k := by have := C.hk; omega
  omega

/-- Every prime vanishes at some index in `[0, k)`. -/
theorem exists_factorization_eq_zero {p : ℕ} (hp : p.Prime) :
    ∃ i < C.k, (C.seq i).factorization p = 0 := by
  set v0 := (C.seq 0).factorization p
  have hv0_lt : v0 < C.k := C.factorization_lt_period 0 hp
  have hdrop : ∀ m ≤ v0, (C.seq m).factorization p = v0 - m := by
    intro m hm
    induction m with
    | zero => simp [v0]
    | succ m ih =>
      have hm' : m ≤ v0 := by omega
      have hpos : 0 < (C.seq m).factorization p := by rw [ih hm']; omega
      rw [C.factorization_succ m hp hpos, ih hm']
      omega
  exact ⟨v0, hv0_lt, by simpa using hdrop v0 le_rfl⟩

/-- The finite prime support `S = ⋃_{i < k} (seq i).primeFactors`. -/
noncomputable def support : Finset ℕ :=
  (Finset.range C.k).biUnion fun i ↦ (C.seq i).primeFactors

theorem prime_of_mem_support {p : ℕ} (hp : p ∈ C.support) : p.Prime := by
  simp only [support, Finset.mem_biUnion, Finset.mem_range] at hp
  obtain ⟨_, _, hmem⟩ := hp
  exact Nat.prime_of_mem_primeFactors hmem

/-- **(C2) Coprimality & size of `Bfactor`:** `Nat.Coprime (Bfactor (seq i)) (seq i)` and
`2 ≤ Bfactor (seq i)`. -/
theorem coprime_Bfactor (i : ℕ) : Nat.Coprime (Bfactor (C.seq i)) (C.seq i) :=
  coprime_Bfactor_self (C.ne_zero i) fun _ hp ↦
    C.factorization_lt_prime i (Nat.prime_of_mem_primeFactors hp)

theorem two_le_Bfactor_seq (i : ℕ) : 2 ≤ Bfactor (C.seq i) :=
  two_le_Bfactor (C.ge_two i) (C.not_prime i)

/-- **(C3) Strict subset:** No element of a reduced cycle is divisible by all primes in `S`. -/
theorem primeFactors_ssubset_support (i : ℕ) (hi : i < C.k) :
    (C.seq i).primeFactors ⊂ C.support := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hp⟩
  · intro heq
    obtain ⟨q, hq, hq_dvd, hq_ndvd⟩ := exists_prime_dvd_arithDeriv_not_dvd
      (C.ge_two i) (C.not_prime i) fun _ hp ↦
        C.factorization_lt_prime i (Nat.prime_of_mem_primeFactors hp)
    have hq_mem_next : q ∈ (C.seq (i + 1)).primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (i + 1))).2 ⟨hq, C.step i ▸ hq_dvd⟩
    have hq_supp : q ∈ C.support := by
      have hmod : C.seq (i + 1) = C.seq ((i + 1) % C.k) := by
        have hdiv : i + 1 = (i + 1) % C.k + C.k * ((i + 1) / C.k) :=
          (Nat.mod_add_div (i + 1) C.k).symm
        have hper_mul : ∀ t j, C.seq (j + C.k * t) = C.seq j := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            intro j
            rw [Nat.mul_succ, ← add_assoc, C.periodic, iht]
        conv_lhs => rw [hdiv]
        exact hper_mul _ _
      rw [hmod] at hq_mem_next
      exact Finset.mem_biUnion.mpr
        ⟨(i + 1) % C.k, Finset.mem_range.mpr (Nat.mod_lt _ (by have := C.hk; omega)), hq_mem_next⟩
    rw [← heq] at hq_supp
    exact hq_ndvd (Nat.dvd_of_mem_primeFactors hq_supp)

/-- **(C4) Multiplicative balance:** `∏_{i < k} logAd (seq i) = 1`. -/
theorem prod_logAd_eq_one : ∏ i ∈ Finset.range C.k, logAd (C.seq i) = 1 := by
  have hterm : ∀ i, logAd (C.seq i) = (C.seq (i + 1) : ℚ) / (C.seq i : ℚ) := by
    intro i; simp [logAd, C.step]
  simp_rw [hterm]
  rw [Finset.prod_div_distrib]
  have hnum : ∏ i ∈ Finset.range C.k, (C.seq (i + 1) : ℚ) =
      ∏ i ∈ Finset.range C.k, (C.seq i : ℚ) := by
    have hk0 : 0 < C.k := by have := C.hk; omega
    obtain ⟨m, hm⟩ : ∃ m, C.k = m + 1 := ⟨C.k - 1, by omega⟩
    rw [hm, Finset.prod_range_succ, Finset.prod_range_succ']
    have hlast : C.seq (m + 1) = C.seq 0 := by simpa [← hm] using C.periodic 0
    rw [hlast, mul_comm]
  rw [hnum, div_self]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (C.ne_zero i)

/-- **(C4) Strict AM-GM:** `k < ∑_{i < k} logAd (seq i)`. -/
theorem sum_logAd_gt_k : (C.k : ℚ) < ∑ i ∈ Finset.range C.k, logAd (C.seq i) := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  have hpos : ∀ i ∈ Finset.range C.k, (0 : ℝ) ≤ (logAd (C.seq i) : ℝ) := fun i _ ↦
    le_of_lt (Rat.cast_pos.mpr (logAd_pos (C.ge_two i)))
  -- Not all `logAd (seq i)` equal 1 (since `seq 0` is not a fixed point)
  have hne1 : (logAd (C.seq 0) : ℝ) ≠ 1 := by
    intro h1
    have hq : logAd (C.seq 0) = 1 := by exact_mod_cast h1
    unfold logAd at hq
    have hmul : (arithDeriv (C.seq 0) : ℚ) = (C.seq 0 : ℚ) := by
      rwa [div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (C.ne_zero 0))] at hq
    exact C.not_fixed 0 (by exact_mod_cast hmul)
  -- Use `log y ≤ y - 1` (strict for `y ≠ 1`), summed over one period.
  have hreal : (C.k : ℝ) < ∑ i ∈ Finset.range C.k, (logAd (C.seq i) : ℝ) := by
    have hlog_sum : ∑ i ∈ Finset.range C.k, Real.log (logAd (C.seq i) : ℝ) = 0 := by
      rw [← Real.log_prod (fun i _ ↦ ne_of_gt (Rat.cast_pos.mpr (logAd_pos (C.ge_two i))))]
      have hprodR : (∏ i ∈ Finset.range C.k, (logAd (C.seq i) : ℝ)) = 1 := by
        exact_mod_cast C.prod_logAd_eq_one
      rw [hprodR, Real.log_one]
    have hle : ∀ i ∈ Finset.range C.k,
        Real.log (logAd (C.seq i) : ℝ) + 1 ≤ (logAd (C.seq i) : ℝ) := by
      intro i _
      have hy : 0 < (logAd (C.seq i) : ℝ) := Rat.cast_pos.mpr (logAd_pos (C.ge_two i))
      linarith [Real.log_le_sub_one_of_pos hy]
    have hlt0 : Real.log (logAd (C.seq 0) : ℝ) + 1 < (logAd (C.seq 0) : ℝ) := by
      have hy : 0 < (logAd (C.seq 0) : ℝ) := Rat.cast_pos.mpr (logAd_pos (C.ge_two 0))
      linarith [Real.log_lt_sub_one_of_pos hy hne1]
    have hsum_lt : ∑ i ∈ Finset.range C.k, (Real.log (logAd (C.seq i) : ℝ) + 1) <
        ∑ i ∈ Finset.range C.k, (logAd (C.seq i) : ℝ) :=
      Finset.sum_lt_sum hle ⟨0, Finset.mem_range.mpr hk0, hlt0⟩
    rw [Finset.sum_add_distrib, hlog_sum, zero_add, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at hsum_lt
    exact hsum_lt
  exact_mod_cast hreal

/-- **(C4) Complete-additivity balance (L0.11):** For any completely additive function
`f : ℕ → ℚ` (satisfying `f (a * b) = f a + f b` for `a ≠ 0, b ≠ 0`),
`∑_{i < k} f (Bfactor (seq i)) = ∑_{i < k} f (rad (seq i))`. -/
theorem sum_completely_additive_Bfactor_eq_rad {f : ℕ → ℚ}
    (hadd : ∀ a b, a ≠ 0 → b ≠ 0 → f (a * b) = f a + f b) :
    ∑ i ∈ Finset.range C.k, f (Bfactor (C.seq i)) =
      ∑ i ∈ Finset.range C.k, f (rad (C.seq i)) := by
  have hdiff : ∀ i, f (C.seq (i + 1)) - f (C.seq i) =
      f (Bfactor (C.seq i)) - f (rad (C.seq i)) := by
    intro i
    have h1 : C.seq (i + 1) = excess (C.seq i) * Bfactor (C.seq i) := by
      rw [C.step, arithDeriv_eq_excess_mul_Bfactor (C.ne_zero i)]
    have h2 : C.seq i = excess (C.seq i) * rad (C.seq i) :=
      (excess_mul_rad (C.ne_zero i)).symm
    have he : excess (C.seq i) ≠ 0 := (excess_pos (C.pos i)).ne'
    have hB : Bfactor (C.seq i) ≠ 0 := by have := C.two_le_Bfactor_seq i; omega
    have hr : rad (C.seq i) ≠ 0 := (rad_pos _).ne'
    calc
      f (C.seq (i + 1)) - f (C.seq i)
        = f (excess (C.seq i) * Bfactor (C.seq i)) - f (excess (C.seq i) * rad (C.seq i)) := by
            rw [h1]; conv_lhs => arg 2; rw [h2]
      _ = (f (excess (C.seq i)) + f (Bfactor (C.seq i))) -
            (f (excess (C.seq i)) + f (rad (C.seq i))) := by
            rw [hadd _ _ he hB, hadd _ _ he hr]
      _ = f (Bfactor (C.seq i)) - f (rad (C.seq i)) := by ring
  have htele : ∑ i ∈ Finset.range C.k, (f (C.seq (i + 1)) - f (C.seq i)) = 0 := by
    have hck : C.seq C.k = C.seq 0 := by simpa using C.periodic 0
    rw [Finset.sum_range_sub (fun i ↦ f (C.seq i)) C.k, hck, sub_self]
  have hsum : ∑ i ∈ Finset.range C.k, (f (Bfactor (C.seq i)) - f (rad (C.seq i))) = 0 := by
    simpa [hdiff] using htele
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum
  exact hsum

/-- Maximum valuation of a prime `p` along the cycle. -/
noncomputable def maxVal (p : ℕ) : ℕ :=
  (Finset.range C.k).sup fun i ↦ (C.seq i).factorization p

theorem le_maxVal {i : ℕ} (hi : i < C.k) (p : ℕ) :
    (C.seq i).factorization p ≤ C.maxVal p :=
  Finset.le_sup (f := fun j ↦ (C.seq j).factorization p) (Finset.mem_range.mpr hi)

theorem le_maxVal_all (i p : ℕ) : (C.seq i).factorization p ≤ C.maxVal p := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  have hmod : C.seq i = C.seq (i % C.k) := by
    have hdiv : i = i % C.k + C.k * (i / C.k) := by rw [add_comm, Nat.div_add_mod]
    have hper_mul : ∀ t j, C.seq (j + C.k * t) = C.seq j := by
      intro t; induction t with
      | zero => simp
      | succ t iht => intro j; rw [Nat.mul_succ, ← add_assoc, C.periodic, iht]
    conv_lhs => rw [hdiv]
    exact hper_mul _ _
  rw [hmod]
  exact C.le_maxVal (Nat.mod_lt i hk0) p

private theorem two_mul_sum_range_succ (L : ℕ) :
    2 * ∑ j ∈ Finset.range L, (j + 1) = L * (L + 1) := by
  induction L with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, Nat.mul_add, ihn]
    ring

/-- Run-average upper bound: for any prime `p`,
`2 * ∑_{i < k} v_p(seq i) ≤ k * maxVal p`. -/
theorem two_mul_sum_factorization_le {p : ℕ} (hp : p.Prime) :
    2 * ∑ i ∈ Finset.range C.k, (C.seq i).factorization p ≤ C.k * C.maxVal p := by
  -- Shift the cycle so index 0 has valuation 0
  obtain ⟨i0, hi0, hzero⟩ := C.exists_factorization_eq_zero hp
  set v : ℕ → ℕ := fun t ↦ (C.seq (i0 + t)).factorization p
  have hv0 : v 0 = 0 := by simpa [v] using hzero
  have hv_per : ∀ t, v (t + C.k) = v t := by
    intro t; dsimp only [v]; rw [← add_assoc, C.periodic]
  have hv_step : ∀ t, 0 < v t → v (t + 1) = v t - 1 := by
    intro t hpos
    simpa [v, add_assoc] using C.factorization_succ (i0 + t) hp hpos
  have hv_le : ∀ t, v t ≤ C.maxVal p := fun t ↦ C.le_maxVal_all (i0 + t) p
  -- Sum over shifted range equals original sum
  have hshift : ∑ i ∈ Finset.range C.k, (C.seq i).factorization p =
      ∑ t ∈ Finset.range C.k, v t := by
    have hper_f : ∀ n, (C.seq (n + C.k)).factorization p = (C.seq n).factorization p := by
      intro n; rw [C.periodic]
    have hrot : ∀ a, ∑ t ∈ Finset.range C.k, (C.seq (a + t)).factorization p =
        ∑ t ∈ Finset.range C.k, (C.seq t).factorization p := by
      intro a
      induction a with
      | zero => simp
      | succ a iha =>
        rw [← iha]
        have h1 := Finset.sum_range_succ (fun t ↦ (C.seq (a + t)).factorization p) C.k
        have h2 := Finset.sum_range_succ' (fun t ↦ (C.seq (a + t)).factorization p) C.k
        have hlast : (C.seq (a + C.k)).factorization p = (C.seq a).factorization p := hper_f a
        have hstep_sum : ∑ t ∈ Finset.range C.k, (C.seq (a + 1 + t)).factorization p =
            ∑ t ∈ Finset.range C.k, (C.seq (a + (t + 1))).factorization p := by
          refine Finset.sum_congr rfl fun t _ ↦ by ring_nf
        rw [hstep_sum]
        simp only [add_zero] at h2
        omega
    exact (hrot i0).symm
  rw [hshift]
  -- Prove by strong induction on `m` that whenever `v m = 0`, `2 * ∑_{t < m} v t ≤ m * maxVal p`
  have hmain : ∀ m, v m = 0 → 2 * ∑ t ∈ Finset.range m, v t ≤ m * C.maxVal p := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hvm
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      -- Look at `v (m - 1)`: if 0, drop 1; if > 0, trace back the maximal descending run!
      by_cases hprev : v (m - 1) = 0
      · have hsplit : ∑ t ∈ Finset.range m, v t =
            (∑ t ∈ Finset.range (m - 1), v t) + v (m - 1) := by
          have := Finset.sum_range_succ v (m - 1)
          rwa [Nat.sub_add_cancel hm] at this
        rw [hsplit, hprev, add_zero]
        have hih := ih (m - 1) (by omega) hprev
        have : (m - 1) * C.maxVal p ≤ m * C.maxVal p := Nat.mul_le_mul_right _ (by omega)
        omega
      · -- Find the largest index `s < m` with `v s = 0` (exists since `v 0 = 0`)
        have hex : ∃ s ∈ Finset.range m, v s = 0 := ⟨0, Finset.mem_range.mpr hm, hv0⟩
        let S0 := (Finset.range m).filter fun s ↦ v s = 0
        have hS0 : S0.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hv0⟩⟩
        let s := S0.max' hS0
        have hs_mem : s ∈ S0 := Finset.max'_mem S0 hS0
        have hs_lt : s < m := Finset.mem_range.mp (Finset.mem_filter.mp hs_mem).1
        have hvs : v s = 0 := (Finset.mem_filter.mp hs_mem).2
        have hpos_after : ∀ t, s < t → t < m → 0 < v t := by
          intro t hst htm
          by_contra h0
          have ht0 : v t = 0 := by omega
          have ht_mem : t ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htm, ht0⟩
          have hle := Finset.le_max' S0 t ht_mem
          omega
        -- On `[s + 1, m - 1]`, `v` decreases by 1 at each step down to `v m = 0`,
        -- so `v (m - 1 - j) = j + 1` for `0 ≤ j < m - 1 - s`, hence `v (s + 1) = m - 1 - s`.
        have hval : ∀ j, j < m - s → v (m - j) = j := by
          intro j
          induction j with
          | zero => intro _; simpa using hvm
          | succ j ihj =>
            intro hj
            have hpos_t : 0 < v (m - (j + 1)) := hpos_after (m - (j + 1)) (by omega) (by omega)
            have hstep_t := hv_step (m - (j + 1)) hpos_t
            have hidx : m - (j + 1) + 1 = m - j := by omega
            rw [hidx, ihj (by omega)] at hstep_t
            omega
        set L := m - s - 1
        have hL_le : L ≤ C.maxVal p := by
          have h1 := hval L (by omega)
          have h2 := hv_le (m - L)
          omega
        -- Split `range m` into `range s` and `[s, m)`
        have hsum_split : ∑ t ∈ Finset.range m, v t =
            (∑ t ∈ Finset.range s, v t) + ∑ t ∈ Finset.Ico s m, v t := by
          rw [← Finset.sum_range_add_sum_Ico v (le_of_lt hs_lt)]
        -- Sum on `[s, m)` equals `0 + L + (L - 1) + ... + 1 = L * (L + 1) / 2`
        have hrun_sum : 2 * ∑ t ∈ Finset.Ico s m, v t = L * (L + 1) := by
          have hIco : ∑ t ∈ Finset.Ico s m, v t = ∑ j ∈ Finset.range L, (j + 1) := by
            rw [Finset.sum_Ico_eq_sum_range]
            have hlen : m - s = L + 1 := by omega
            rw [hlen, Finset.sum_range_succ', add_zero, hvs, add_zero]
            have hrev : ∑ j ∈ Finset.range L, v (s + (j + 1)) =
                ∑ j ∈ Finset.range L, v (s + (L - 1 - j + 1)) :=
              (Finset.sum_range_reflect (fun j ↦ v (s + (j + 1))) L).symm
            rw [hrev]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_lt : j < L := Finset.mem_range.mp hj
            have hidx : s + (L - 1 - j + 1) = m - (j + 1) := by omega
            rw [hidx, hval (j + 1) (by omega)]
          rw [hIco]
          exact two_mul_sum_range_succ L
        have hih := ih s hs_lt hvs
        rw [hsum_split, Nat.mul_add, hrun_sum]
        have hLm : L * (L + 1) ≤ (L + 1) * C.maxVal p := by
          rw [mul_comm L (L + 1)]
          exact Nat.mul_le_mul_left (L + 1) hL_le
        have hms : s + (L + 1) = m := by omega
        calc
          2 * ∑ t ∈ Finset.range s, v t + L * (L + 1)
            ≤ s * C.maxVal p + (L + 1) * C.maxVal p := Nat.add_le_add hih hLm
          _ = (s + (L + 1)) * C.maxVal p := (Nat.add_mul _ _ _).symm
          _ = m * C.maxVal p := by rw [hms]
  exact hmain C.k (by simpa [hv0] using hv_per 0)

/-- **L0.12 (Tightened AM-GM):** `2 < ∑_{p ∈ S} (maxVal p : ℚ) / p`. -/
theorem two_lt_sum_maxVal_div_prime :
    (2 : ℚ) < ∑ p ∈ C.support, (C.maxVal p : ℚ) / (p : ℚ) := by
  have hsum_L := C.sum_logAd_gt_k
  have hswap : ∑ i ∈ Finset.range C.k, logAd (C.seq i) =
      ∑ p ∈ C.support, (∑ i ∈ Finset.range C.k, ((C.seq i).factorization p : ℚ)) / (p : ℚ) := by
    calc
      ∑ i ∈ Finset.range C.k, logAd (C.seq i)
        = ∑ i ∈ Finset.range C.k, ∑ p ∈ C.support, ((C.seq i).factorization p : ℚ) / (p : ℚ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [logAd_eq_sum (C.ne_zero i)]
          refine Finset.sum_subset ?_ fun p _ hp ↦ ?_
          · intro p hp
            exact Finset.mem_biUnion.mpr ⟨i, hi, hp⟩
          · have h0 : (C.seq i).factorization p = 0 :=
              Finsupp.notMem_support_iff.mp hp
            simp [h0]
      _ = ∑ p ∈ C.support, ∑ i ∈ Finset.range C.k, ((C.seq i).factorization p : ℚ) / (p : ℚ) :=
          Finset.sum_comm
      _ = ∑ p ∈ C.support, (∑ i ∈ Finset.range C.k, ((C.seq i).factorization p : ℚ)) / (p : ℚ) := by
          refine Finset.sum_congr rfl fun p _ ↦ (Finset.sum_div _ _ _).symm
  have hbound : ∑ p ∈ C.support,
        (∑ i ∈ Finset.range C.k, ((C.seq i).factorization p : ℚ)) / (p : ℚ) ≤
      ((C.k : ℚ) / 2) * ∑ p ∈ C.support, (C.maxVal p : ℚ) / (p : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := C.prime_of_mem_support hp
    have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp_prime.pos
    have hnat := C.two_mul_sum_factorization_le hp_prime
    have hQ : (2 : ℚ) * (∑ i ∈ Finset.range C.k, ((C.seq i).factorization p : ℚ)) ≤
        (C.k : ℚ) * (C.maxVal p : ℚ) := by exact_mod_cast hnat
    rw [div_mul_div_comm, div_le_div_iff₀ hpQ (by positivity)]
    nlinarith
  have hkQ : (0 : ℚ) < (C.k : ℚ) := Nat.cast_pos.mpr (by have := C.hk; omega)
  have hlt : (C.k : ℚ) < ((C.k : ℚ) / 2) * ∑ p ∈ C.support, (C.maxVal p : ℚ) / (p : ℚ) :=
    lt_of_lt_of_le (hswap ▸ hsum_L) hbound
  nlinarith

end ReducedCycle

/-- **Theorem 8.1 (Stage 2 Master Reduction):** Any counterexample to `no_nontrivial_cycles`
yields a minimal-period `ReducedCycle`. -/
theorem exists_reducedCycle_of_not_fixed {n k : ℕ} (hk : 0 < k)
    (hper : arithDeriv^[k] n = n) (hne : arithDeriv n ≠ n) :
    Nonempty ReducedCycle := by
  classical
  have hex : ∃ j, 0 < j ∧ arithDeriv^[j] n = n := ⟨k, hk, hper⟩
  let k0 := Nat.find hex
  have hk0_spec : 0 < k0 ∧ arithDeriv^[k0] n = n := Nat.find_spec hex
  have hk0_min : ∀ j, 0 < j → j < k0 → arithDeriv^[j] n ≠ n := fun j hj hlt h ↦
    Nat.find_min hex hlt ⟨hj, h⟩
  have hk0_ge2 : 2 ≤ k0 := by
    by_contra h
    have h1 : k0 = 1 := by omega
    rw [h1, Function.iterate_one] at hk0_spec
    exact hne hk0_spec.2
  let seq : ℕ → ℕ := fun i ↦ arithDeriv^[i] n
  have hstep : ∀ i, seq (i + 1) = arithDeriv (seq i) := fun i ↦ Function.iterate_succ_apply' _ i n
  have hper_seq : ∀ i, seq (i + k0) = seq i := by
    intro i
    simp only [seq, Function.iterate_add_apply, hk0_spec.2]
  have hnot_fixed : ∀ i, arithDeriv (seq i) ≠ seq i := by
    intro i hfix
    have hconst : ∀ m, arithDeriv^[m] (seq i) = seq i := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
    have hwrap : ∀ m, seq (i + m) = seq i := by
      intro m
      dsimp only [seq]
      rw [add_comm, Function.iterate_add_apply]
      exact hconst m
    -- Pick a multiple of `k0` ≥ `i`
    have hmul : ∀ t, seq (t * k0) = n := by
      intro t
      induction t with
      | zero => simp [seq]
      | succ t iht => rw [Nat.succ_mul, hper_seq, iht]
    have hi_le : i ≤ (i + 1) * k0 := by nlinarith
    have h1 : seq ((i + 1) * k0) = seq i := by
      have := hwrap ((i + 1) * k0 - i)
      rwa [Nat.add_sub_cancel' hi_le] at this
    rw [hmul (i + 1)] at h1
    exact hne (h1 ▸ hfix)
  have hge2 : ∀ i, 2 ≤ seq i := by
    intro i
    by_contra h
    have hle1 : seq i ≤ 1 := by omega
    have h0 : seq (i + 1) = 0 := by
      rw [hstep]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0]; exact arithDeriv_zero
      · rw [h1]; exact arithDeriv_one
    exact hnot_fixed (i + 1) (by rw [h0]; exact arithDeriv_zero)
  have hnot_prime : ∀ i, ¬ (seq i).Prime := by
    intro i hp
    have h1 : seq (i + 1) = 1 := by rw [hstep, arithDeriv_prime hp]
    have := hge2 (i + 1)
    omega
  have hdist : ∀ i j, i < k0 → j < k0 → seq i = seq j → i = j := by
    intro i j hi hj heq
    by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne_ij) (by omega)
    have hshift : seq (k0 - j + i) = n := by
      have h1 : arithDeriv^[k0 - j] (seq j) = arithDeriv^[k0 - j] (seq i) := by rw [heq]
      simp only [seq, ← Function.iterate_add_apply] at h1
      have hja : k0 - j + j = k0 := by omega
      rw [hja, hk0_spec.2] at h1
      exact h1.symm
    exact hk0_min (k0 - j + i) (by omega) (by omega) hshift
  exact ⟨⟨k0, hk0_ge2, seq, hper_seq, hstep, hge2, hnot_prime, hnot_fixed, hdist⟩⟩

end LeanLab.A003415
