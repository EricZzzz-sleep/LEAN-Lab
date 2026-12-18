import LeanLab.A003415.TwoCycles

/-!
# Layer 0 (L0.10) & Road A1 Extras: Squarefree `k`-Cycles and 2-Cycle Parity / Semiprimes

This file formalizes:

* **L0.10 (`squarefree_sum_recip_gt`, `squarefree_support_card_ge_59`,
  `squarefree_prod_support_ge_277`, `squarefree_three_cycle_sum_recip_gt_three`,
  `squarefree_three_cycle_support_card_ge_336`):**
  Every squarefree `k`-cycle (`k ≥ 2`) satisfies
  `∑ p ∈ C.support, 1 / p > k / ⌊k / 2⌋ ≥ 2`, hence uses at least `59` distinct primes with
  `277# ≤ ∏ p ∈ C.support, p`. For `k = 3`, `∑ p ∈ C.support, 1 / p > 3` and `|S| ≥ 336`.
* **2-Cycle Parity (`arithDeriv_odd_squarefree_mod_two`, `two_cycle_parity_bounds`,
  `notes/proofs.md` Prop. 5.4):** Parity and odd-prime-count bounds (`ω(n) ≥ 9` if both odd,
  `ω(n) ≥ 10` if `2 ∣ m`) for any 2-cycle `n < m`.
* **2-Cycle Semiprime Reduction (`two_cycle_semiprime_iff`, `notes/proofs.md` Prop. 5.5):**
  Exact equivalence `(n, q₁ q₂)` is a 2-cycle iff `Squarefree n`, `¬ q₁ ∣ n`, `n = q₁ + q₂`,
  and `arithDeriv n = q₁ * n - q₁ ^ 2`.
-/

namespace LeanLab.A003415

/-! ### L0.10: Squarefree `k`-Cycle Lower Bounds -/

namespace ReducedCycle

variable (C : ReducedCycle)

/-- In a squarefree reduced cycle, no prime divides two consecutive elements, so each prime
divides at most `C.k / 2` elements of the cycle. -/
theorem squarefree_count_dvd_le (hsq : ∀ i < C.k, Squarefree (C.seq i)) {p : ℕ} (hp : p.Prime) :
    ((Finset.range C.k).filter fun i ↦ p ∣ C.seq i).card ≤ C.k / 2 := by
  have hk0 : 0 < C.k := by have := C.hk; omega
  let A := (Finset.range C.k).filter fun i ↦ p ∣ C.seq i
  let f : ℕ → ℕ := fun i ↦ (i + 1) % C.k
  have hf_inj : ∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j := by
    intro i hi j hj heq
    have hi_lt : i < C.k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj_lt : j < C.k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    dsimp only [f] at heq
    by_cases hi1 : i + 1 = C.k
    · rw [hi1, Nat.mod_self] at heq
      by_cases hj1 : j + 1 = C.k
      · omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at heq
      by_cases hj1 : j + 1 = C.k
      · rw [hj1, Nat.mod_self] at heq; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at heq; omega
  have hdisj : Disjoint A (A.image f) := by
    rw [Finset.disjoint_left]
    intro j hjA hjImg
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hjImg
    have hi_lt : i < C.k := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
    have hpi : p ∣ C.seq i := (Finset.mem_filter.mp hiA).2
    have hpj : p ∣ C.seq (f i) := (Finset.mem_filter.mp hjA).2
    have hv_le1 : (C.seq i).factorization p ≤ 1 :=
      (squarefree_iff_factorization_le_one (C.ne_zero i)).mp (hsq i hi_lt) p hp
    have hv_pos : 0 < (C.seq i).factorization p :=
      (hp.dvd_iff_one_le_factorization (C.ne_zero i)).mp hpi
    have hv1 : (C.seq i).factorization p = 1 := by omega
    have hsucc : (C.seq (i + 1)).factorization p = 0 := by
      rw [C.factorization_succ i hp hv_pos, hv1]
    have hmod : C.seq (i + 1) = C.seq (f i) := by
      have hdiv : i + 1 = (i + 1) % C.k + C.k * ((i + 1) / C.k) := (Nat.mod_add_div _ C.k).symm
      have hper_mul : ∀ t m, C.seq (m + C.k * t) = C.seq m := by
        intro t; induction t with
        | zero => simp
        | succ t iht => intro m; rw [Nat.mul_succ, ← add_assoc, C.periodic, iht]
      conv_lhs => rw [hdiv]
      exact hper_mul _ _
    rw [hmod] at hsucc
    have hpos_j : 0 < (C.seq (f i)).factorization p :=
      (hp.dvd_iff_one_le_factorization (C.ne_zero (f i))).mp hpj
    omega
  have hsub : A ∪ A.image f ⊆ Finset.range C.k := by
    refine Finset.union_subset (Finset.filter_subset _ _) fun x hx ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (Nat.mod_lt _ hk0)
  have hcard_union : (A ∪ A.image f).card ≤ C.k := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hf_inj] at hcard_union
  change A.card ≤ C.k / 2
  omega

/-- **L0.10 (Reciprocal Sum Bound):** Every squarefree `k`-cycle (`k ≥ 2`) satisfies
`k / ⌊k / 2⌋ < ∑ p ∈ C.support, 1 / p`. -/
theorem squarefree_sum_recip_gt (hsq : ∀ i < C.k, Squarefree (C.seq i)) :
    (C.k : ℚ) / ((C.k / 2 : ℕ) : ℚ) < ∑ p ∈ C.support, (1 : ℚ) / (p : ℚ) := by
  have hk2 := C.hk
  have hhalf_pos : 0 < C.k / 2 := by omega
  have hhalfQ : (0 : ℚ) < ((C.k / 2 : ℕ) : ℚ) := Nat.cast_pos.mpr hhalf_pos
  have hswap : ∑ i ∈ Finset.range C.k, logAd (C.seq i) =
      ∑ p ∈ C.support,
        ((((Finset.range C.k).filter fun i ↦ p ∣ C.seq i).card : ℕ) : ℚ) / (p : ℚ) := by
    calc
      ∑ i ∈ Finset.range C.k, logAd (C.seq i)
        = ∑ i ∈ Finset.range C.k, ∑ p ∈ C.support,
            if p ∣ C.seq i then (1 : ℚ) / (p : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_lt : i < C.k := Finset.mem_range.mp hi
          rw [logAd_of_squarefree (C.ne_zero i) (hsq i hi_lt)]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext p
          simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero (C.ne_zero i)]
          constructor
          · rintro ⟨hp_p, hdvd⟩
            exact ⟨Finset.mem_biUnion.mpr ⟨i, hi,
              (Nat.mem_primeFactors_of_ne_zero (C.ne_zero i)).2 ⟨hp_p, hdvd⟩⟩, hdvd⟩
          · rintro ⟨hpS, hdvd⟩
            exact ⟨C.prime_of_mem_support hpS, hdvd⟩
      _ = ∑ p ∈ C.support, ∑ i ∈ Finset.range C.k,
            if p ∣ C.seq i then (1 : ℚ) / (p : ℚ) else 0 := Finset.sum_comm
      _ = ∑ p ∈ C.support,
            ((((Finset.range C.k).filter fun i ↦ p ∣ C.seq i).card : ℕ) : ℚ) / (p : ℚ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hbound : ∑ p ∈ C.support,
        ((((Finset.range C.k).filter fun i ↦ p ∣ C.seq i).card : ℕ) : ℚ) / (p : ℚ) ≤
      ((C.k / 2 : ℕ) : ℚ) * ∑ p ∈ C.support, (1 : ℚ) / (p : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_prime : p.Prime := C.prime_of_mem_support hp
    have hcnt := C.squarefree_count_dvd_le hsq hp_prime
    have hcntQ : ((((Finset.range C.k).filter fun i ↦ p ∣ C.seq i).card : ℕ) : ℚ) ≤
        ((C.k / 2 : ℕ) : ℚ) := by exact_mod_cast hcnt
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hcntQ (le_of_lt (Nat.cast_pos.mpr hp_prime.pos))
  have hlt : (C.k : ℚ) < ((C.k / 2 : ℕ) : ℚ) * ∑ p ∈ C.support, (1 : ℚ) / (p : ℚ) :=
    lt_of_lt_of_le (hswap ▸ C.sum_logAd_gt_k) hbound
  rwa [div_lt_iff₀ hhalfQ, mul_comm]

/-- **L0.10 (Universal `> 2` Bound):** Every squarefree `k`-cycle (`k ≥ 2`) satisfies
`2 < ∑ p ∈ C.support, 1 / p`. -/
theorem squarefree_sum_recip_gt_two (hsq : ∀ i < C.k, Squarefree (C.seq i)) :
    (2 : ℚ) < ∑ p ∈ C.support, (1 : ℚ) / (p : ℚ) := by
  have hk2 := C.hk
  have hhalf_pos : 0 < C.k / 2 := by omega
  have h2le : (2 : ℚ) ≤ (C.k : ℚ) / ((C.k / 2 : ℕ) : ℚ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hhalf_pos)]
    have hnat : 2 * (C.k / 2) ≤ C.k := by omega
    exact_mod_cast hnat
  exact lt_of_le_of_lt h2le (C.squarefree_sum_recip_gt hsq)

/-- **L0.10 (Prime Count `≥ 59`):** Every squarefree `k`-cycle (`k ≥ 2`) uses at least `59`
distinct primes. -/
theorem squarefree_support_card_ge_59 (hsq : ∀ i < C.k, Squarefree (C.seq i)) :
    59 ≤ C.support.card := by
  have hgt2 := C.squarefree_sum_recip_gt_two hsq
  by_contra hlt
  have hle58 : C.support.card ≤ (TwoCycleCert.primesUpTo 271).length := by
    rw [TwoCycleCert.primes271_len]; omega
  have h1 := TwoCycleCert.sum_recip_le_primesUpTo (by omega : 1 ≤ 271) (by omega : 271 ≤ 277)
    (fun p hp ↦ C.prime_of_mem_support hp) hle58
  have h2 := TwoCycleCert.sum_recip_primesUpTo_le_scaled (by omega : 271 ≤ 277)
  have h3 : (TwoCycleCert.scaledRecipUpper 271 : ℚ) / 100000 < 2 := by
    have hQ : (TwoCycleCert.scaledRecipUpper 271 : ℚ) < 200000 := by
      exact_mod_cast TwoCycleCert.primes271_recip
    linarith
  linarith

/-- **L0.10 (Primorial Bound):** The product of all primes in a squarefree `k`-cycle is at least
`277#`. -/
theorem squarefree_prod_support_ge_277 (hsq : ∀ i < C.k, Squarefree (C.seq i)) :
    (TwoCycleCert.primesUpTo 277).prod ≤ ∏ p ∈ C.support, p := by
  have hcard : (TwoCycleCert.primesUpTo 277).length ≤ C.support.card := by
    rw [TwoCycleCert.primes277_len]
    exact C.squarefree_support_card_ge_59 hsq
  exact TwoCycleCert.primorial_le_prod (by omega : 1 ≤ 277) (by omega : 277 ≤ 277)
    (fun p hp ↦ C.prime_of_mem_support hp) hcard

/-- **L0.10 (`k = 3` Bound):** Every squarefree 3-cycle satisfies `3 < ∑ p ∈ C.support, 1 / p`. -/
theorem squarefree_three_cycle_sum_recip_gt_three (hsq : ∀ i < C.k, Squarefree (C.seq i))
    (hk3 : C.k = 3) : (3 : ℚ) < ∑ p ∈ C.support, (1 : ℚ) / (p : ℚ) := by
  have h := C.squarefree_sum_recip_gt hsq
  rw [hk3] at h
  simpa using h

/-- **L0.10 (`k = 3` Elementary Prime-Count Bound):** Every squarefree 3-cycle uses at least
`336` distinct primes (since `∑_{p ≤ 271} 1 / p < 2` and every prime `> 271` is `≥ 277`). -/
theorem squarefree_three_cycle_support_card_ge_336 (hsq : ∀ i < C.k, Squarefree (C.seq i))
    (hk3 : C.k = 3) : 336 ≤ C.support.card := by
  have hgt3 := C.squarefree_three_cycle_sum_recip_gt_three hsq hk3
  have hPcard0 : (TwoCycleCert.primesUpTo 271).toFinset.card = 58 := by
    rw [TwoCycleCert.primesUpTo_card, TwoCycleCert.primes271_len]
  have hPmem : ∀ p, p ∈ (TwoCycleCert.primesUpTo 271).toFinset ↔ p ≤ 271 ∧ p.Prime := fun p ↦ by
    rw [List.mem_toFinset, TwoCycleCert.mem_primesUpTo_iff (by omega : 271 ≤ 277)]
  have hPsum_lt2 : ∑ p ∈ (TwoCycleCert.primesUpTo 271).toFinset, (1 : ℚ) / (p : ℚ) < 2 := by
    have h1 := TwoCycleCert.sum_recip_primesUpTo_le_scaled (by omega : 271 ≤ 277)
    have hQ : (TwoCycleCert.scaledRecipUpper 271 : ℚ) < 200000 := by
      exact_mod_cast TwoCycleCert.primes271_recip
    linarith
  generalize (TwoCycleCert.primesUpTo 271).toFinset = P at hPcard0 hPmem hPsum_lt2
  set S := C.support
  have hS_split : S = (S ∩ P) ∪ (S \ P) := (TwoCycleCert.finset_inter_union_sdiff S P).symm
  have hP_split : P = (S ∩ P) ∪ (P \ S) := by
    rw [Finset.inter_comm]; exact (TwoCycleCert.finset_inter_union_sdiff P S).symm
  have hdisj_S : Disjoint (S ∩ P) (S \ P) := TwoCycleCert.finset_disjoint_inter_sdiff S P
  have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
    rw [Finset.inter_comm]; exact TwoCycleCert.finset_disjoint_inter_sdiff P S
  have hS_card : S.card = (S ∩ P).card + (S \ P).card := by
    rw [← Finset.card_union_of_disjoint hdisj_S, ← hS_split]
  have hP_card : P.card = (S ∩ P).card + (P \ S).card := by
    rw [← Finset.card_union_of_disjoint hdisj_P, ← hP_split]
  -- Every prime `q ∈ S \ P` satisfies `277 ≤ q`
  have hS_out : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ((S \ P).card : ℚ) / 277 := by
    calc
      ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ∑ _q ∈ S \ P, (1 : ℚ) / 277 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqp : q.Prime := C.prime_of_mem_support (Finset.mem_sdiff.mp hq).1
        have hqP : q ∉ P := (Finset.mem_sdiff.mp hq).2
        have hq272 : 272 ≤ q := by
          by_contra hlt
          exact hqP ((hPmem q).mpr ⟨by omega, hqp⟩)
        have hq277 : 277 ≤ q := by
          have h272 : q ≠ 272 := by intro h; rw [h] at hqp; norm_num at hqp
          have h273 : q ≠ 273 := by intro h; rw [h] at hqp; norm_num at hqp
          have h274 : q ≠ 274 := by intro h; rw [h] at hqp; norm_num at hqp
          have h275 : q ≠ 275 := by intro h; rw [h] at hqp; norm_num at hqp
          have h276 : q ≠ 276 := by intro h; rw [h] at hqp; norm_num at hqp
          omega
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq277)
      _ = ((S \ P).card : ℚ) / 277 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hP_out : ((P \ S).card : ℚ) / 277 ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
    calc
      ((P \ S).card : ℚ) / 277 = ∑ _p ∈ P \ S, (1 : ℚ) / 277 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have ⟨hple, hpp⟩ := (hPmem p).mp (Finset.mem_sdiff.mp hp).1
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpp.pos)
          (by exact_mod_cast (by omega : p ≤ 277))
  have hS_sum : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) =
      ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) := by
    rw [← Finset.sum_union hdisj_S, ← hS_split]
  have hP_sum : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) =
      ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
    rw [← Finset.sum_union hdisj_P, ← hP_split]
  have hdiff_Q : ((S \ P).card : ℚ) - ((P \ S).card : ℚ) = (S.card : ℚ) - 58 := by
    have h1 : (S.card : ℚ) = ((S ∩ P).card : ℚ) + ((S \ P).card : ℚ) := by exact_mod_cast hS_card
    have h2 : (58 : ℚ) = ((S ∩ P).card : ℚ) + ((P \ S).card : ℚ) := by
      have hnat : 58 = (S ∩ P).card + (P \ S).card := by omega
      exact_mod_cast hnat
    linarith
  have hlt_S : (3 : ℚ) < 2 + ((S.card : ℚ) - 58) / 277 := by linarith
  have hS_gt : (335 : ℚ) < (S.card : ℚ) := by linarith
  have hS_nat : 335 < S.card := by exact_mod_cast hS_gt
  omega

end ReducedCycle

/-! ### 2-Cycle Parity Constraints (Prop. 5.4) and Semiprime Reduction (Prop. 5.5) -/

/-- For an odd squarefree integer `n`, `arithDeriv n % 2 = n.primeFactors.card % 2`. -/
theorem arithDeriv_odd_squarefree_mod_two {n : ℕ} (hsq : Squarefree n) (hodd : Odd n) :
    arithDeriv n % 2 = n.primeFactors.card % 2 := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  rw [arithDeriv_eq_sum_primeFactors]
  have hterm : ∀ p ∈ n.primeFactors, n.factorization p * (n / p) % 2 = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hv_le1 := (squarefree_iff_factorization_le_one hn0).mp hsq p hpp
    have hv_pos : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp))
    have hv1 : n.factorization p = 1 := by omega
    rw [hv1, one_mul]
    have hmul : (n / p) * p = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨k, hk⟩ := hodd
    by_contra hne1
    have heven : 2 ∣ n / p := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := hmul ▸ dvd_mul_of_dvd_left heven p
    omega
  rw [Finset.sum_nat_mod]
  have hcongr : ∑ p ∈ n.primeFactors, n.factorization p * (n / p) % 2 =
      ∑ _p ∈ n.primeFactors, 1 := Finset.sum_congr rfl hterm
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]

/-- Any set of at most `8` odd primes has reciprocal sum `< 1` (bounded by
`1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 + 1/19 + 1/23 < 1`). -/
private theorem sum_recip_odd_primes_lt_one {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hodd : ∀ p ∈ S, p ≠ 2) (hcard : S.card ≤ 8) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) < 1 := by
  let P : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}
  have hPcard : P.card = 8 := by decide
  have hPmem : ∀ p, p ∈ P ↔ 3 ≤ p ∧ p ≤ 23 ∧ p.Prime := by
    intro p
    constructor
    · intro hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by omega, by omega, by norm_num⟩
    · rintro ⟨h3, h23, hpp⟩
      interval_cases p <;> first | decide | norm_num at hpp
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
  have hS_ub : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ((S \ P).card : ℚ) / 23 := by
    calc
      ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ∑ _q ∈ S \ P, (1 : ℚ) / 23 := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqS := (Finset.mem_sdiff.mp hq).1
        have hqP := (Finset.mem_sdiff.mp hq).2
        have hqp := hprime q hqS
        have hq3 : 3 ≤ q := by have := hqp.two_le; have := hodd q hqS; omega
        have hq24 : 23 ≤ q := by
          by_contra hlt
          exact hqP ((hPmem q).mpr ⟨hq3, by omega, hqp⟩)
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq24)
      _ = ((S \ P).card : ℚ) / 23 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hP_lb : ((P \ S).card : ℚ) / 23 ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
    calc
      ((P \ S).card : ℚ) / 23 = ∑ _p ∈ P \ S, (1 : ℚ) / 23 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have ⟨_, hle23, hpp⟩ := (hPmem p).mp (Finset.mem_sdiff.mp hp).1
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpp.pos) (by exact_mod_cast hle23)
  have hmid : ((S \ P).card : ℚ) / 23 ≤ ((P \ S).card : ℚ) / 23 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard_diff) (by norm_num)
  have hle_P : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ ∑ p ∈ P, (1 : ℚ) / (p : ℚ) := by
    have h1 : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) =
        ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) := by
      rw [← Finset.sum_union hdisj_S, ← hS_split]
    have h2 : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) =
        ∑ p ∈ S ∩ P, (1 : ℚ) / (p : ℚ) + ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
      rw [← Finset.sum_union hdisj_P, ← hP_split]
    linarith
  have hP_lt1 : ∑ p ∈ P, (1 : ℚ) / (p : ℚ) < 1 := by
    simp only [P]
    norm_num
  linarith

/-- **2-Cycle Parity Constraints (`notes/proofs.md` Prop. 5.4):** For any 2-cycle `n < m`:
1. At most one of `n, m` is even.
2. If `2 ∣ n`, then `Even m.primeFactors.card`.
3. If `2 ∣ m`, then `Odd n`, `Even n.primeFactors.card`, and `10 ≤ n.primeFactors.card`.
4. If both `n` and `m` are odd, then both `ω(n)` and `ω(m)` are odd, and `9 ≤ n.primeFactors.card`.
-/
theorem two_cycle_parity_bounds {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hlt : n < m) :
    ¬ (2 ∣ n ∧ 2 ∣ m) ∧
    (2 ∣ n → Even m.primeFactors.card) ∧
    (2 ∣ m → Odd n ∧ Even n.primeFactors.card ∧ 10 ≤ n.primeFactors.card) ∧
    (Odd n → Odd m → Odd n.primeFactors.card ∧ Odd m.primeFactors.card ∧
      9 ≤ n.primeFactors.card) := by
  have hne : n ≠ m := ne_of_lt hlt
  obtain ⟨hsq_n, hsq_m, hcop, _⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hnot_both : ¬ (2 ∣ n ∧ 2 ∣ m) := by
    rintro ⟨h2n, h2m⟩
    exact Nat.prime_two.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h2n h2m)
  have hLn_gt1 : (1 : ℚ) < ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
    rw [← logAd_of_squarefree hsq_n.ne_zero hsq_n]
    unfold logAd
    rw [hnm, one_lt_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hsq_n.ne_zero))]
    exact_mod_cast hlt
  have hodd_ge9 : Odd n → 9 ≤ n.primeFactors.card := by
    intro hodd_n
    by_contra hlt9
    have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
      intro p hp h2
      subst h2
      have h2n : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := hodd_n
      omega
    have := sum_recip_odd_primes_lt_one (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hne2
      (by omega)
    linarith
  refine ⟨hnot_both, ?_, ?_, ?_⟩
  · intro h2n
    have hodd_m : Odd m := by
      have : ¬ 2 ∣ m := fun h2m ↦ hnot_both ⟨h2n, h2m⟩
      exact Nat.odd_iff.mpr (by omega)
    have hmod := arithDeriv_odd_squarefree_mod_two hsq_m hodd_m
    rw [hmn] at hmod
    have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
    exact Nat.even_iff.mpr (by omega)
  · intro h2m
    have hodd_n : Odd n := by
      have : ¬ 2 ∣ n := fun h2n ↦ hnot_both ⟨h2n, h2m⟩
      exact Nat.odd_iff.mpr (by omega)
    have hmod := arithDeriv_odd_squarefree_mod_two hsq_n hodd_n
    rw [hnm] at hmod
    have h0 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
    have heven_card : Even n.primeFactors.card := Nat.even_iff.mpr (by omega)
    have hge9 := hodd_ge9 hodd_n
    obtain ⟨t, ht⟩ := heven_card
    exact ⟨hodd_n, ⟨t, ht⟩, by omega⟩
  · intro hodd_n hodd_m
    have hmod_n := arithDeriv_odd_squarefree_mod_two hsq_n hodd_n
    have hmod_m := arithDeriv_odd_squarefree_mod_two hsq_m hodd_m
    rw [hnm] at hmod_n
    rw [hmn] at hmod_m
    have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd_m
    have hn1 : n % 2 = 1 := Nat.odd_iff.mp hodd_n
    exact ⟨Nat.odd_iff.mpr (by omega), Nat.odd_iff.mpr (by omega), hodd_ge9 hodd_n⟩

/-- **Semiprime 2-Cycle Reduction (`notes/proofs.md` Prop. 5.5):** For primes `q₁ < q₂`,
`(n, q₁ * q₂)` is a nontrivial 2-cycle iff `Squarefree n`, `¬ q₁ ∣ n`, `n = q₁ + q₂`,
and `arithDeriv n = q₁ * n - q₁ ^ 2`. -/
theorem two_cycle_semiprime_iff {n q1 q2 : ℕ} (hq1 : q1.Prime) (hq2 : q2.Prime) (hq12 : q1 < q2) :
    (arithDeriv n = q1 * q2 ∧ arithDeriv (q1 * q2) = n ∧ n ≠ q1 * q2) ↔
      (Squarefree n ∧ ¬ q1 ∣ n ∧ n = q1 + q2 ∧ arithDeriv n = q1 * n - q1 ^ 2) := by
  have hd_semi : arithDeriv (q1 * q2) = q1 + q2 := by
    rw [arithDeriv_mul, arithDeriv_prime hq1, arithDeriv_prime hq2]; ring
  constructor
  · rintro ⟨hnm, hmn, hne⟩
    obtain ⟨hsq_n, _, hcop, _⟩ := (two_cycle_iff_conj4 n (q1 * q2)).mp ⟨hnm, hmn, hne⟩
    have hn_eq : n = q1 + q2 := by rw [← hmn, hd_semi]
    have hndvd : ¬ q1 ∣ n := fun h ↦
      hq1.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h (dvd_mul_right q1 q2))
    have hdn_eq : arithDeriv n = q1 * n - q1 ^ 2 := by
      rw [hnm, hn_eq]
      have : q1 * (q1 + q2) = q1 * q2 + q1 ^ 2 := by ring
      omega
    exact ⟨hsq_n, hndvd, hn_eq, hdn_eq⟩
  · rintro ⟨_, _, hn_eq, hdn_eq⟩
    have hnm : arithDeriv n = q1 * q2 := by
      rw [hdn_eq, hn_eq]
      have : q1 * (q1 + q2) = q1 * q2 + q1 ^ 2 := by ring
      omega
    have hmn : arithDeriv (q1 * q2) = n := by rw [hd_semi, hn_eq]
    have hne : n ≠ q1 * q2 := by
      have h1 := hq1.two_le
      have h2 := hq2.two_le
      nlinarith only [hn_eq, hq12, h1, h2]
    exact ⟨hnm, hmn, hne⟩

end LeanLab.A003415
