import LeanLab.A003415.Valuations

/-!
# Layer 0 (L0.8 & L0.9): Exact Equivalence and Lower Bounds for 2-Cycles

This file formalizes:

* **L0.8 (`two_cycle_iff_conj4`):** A pair `(n, m)` forms a nontrivial 2-cycle of `arithDeriv`
  (`arithDeriv n = m`, `arithDeriv m = n`, `n ≠ m`) if and only if `n` and `m` are coprime
  squarefree positive integers whose prime-reciprocal sums satisfy
  `(∑ p ∈ n.primeFactors, 1 / p) * (∑ q ∈ m.primeFactors, 1 / q) = 1`
  (Ufnarovski–Åhlander Conjecture 4).
* **L0.9 (`two_cycle_omega_ge_59`, `two_cycle_prod_ge_primorial_277`, `two_cycle_min_gt`):**
  Every nontrivial 2-cycle `(n, m)` uses at least `59` distinct prime factors, satisfies
  `277# ≤ n * m`, `296 * 10^54 < max n m`, and `216 * 10^54 < min n m` (so both `n` and `m`
  exceed `2.16 × 10^56 > 10^56`).
-/

namespace LeanLab.A003415

/-! ### L0.8: Squarefree–Coprime Equivalence (U–Å Conjecture 4) -/

private theorem squarefree_iff_factorization_le_one {n : ℕ} (hn : n ≠ 0) :
    Squarefree n ↔ ∀ p, p.Prime → n.factorization p ≤ 1 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp
    by_contra hgt
    have h2 : 2 ≤ n.factorization p := by omega
    have hdvd : p * p ∣ n := by
      simpa [sq] using dvd_trans (pow_dvd_pow p h2) (Nat.ordProj_dvd n p)
    exact h p hp hdvd
  · intro h p hp hdvd
    have h2 : 2 ≤ n.factorization p := by
      have hdvd' : p ^ 2 ∣ n := by simpa [sq] using hdvd
      exact (hp.pow_dvd_iff_le_factorization hn).mp hdvd'
    have := h p hp
    omega

private theorem logAd_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    logAd n = ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) := by
  rw [logAd_eq_sum hn]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : n.factorization p ≤ 1 := (squarefree_iff_factorization_le_one hn).mp hsq p hp_prime
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have h1 : n.factorization p = 1 := by omega
  simp [h1]

private theorem rad_eq_self_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    rad n = n := by
  unfold rad
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_rhs => rw [← hprod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : n.factorization p ≤ 1 := (squarefree_iff_factorization_le_one hn).mp hsq p hp_prime
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have h1 : n.factorization p = 1 := by omega
  simp [h1]

/-- **L0.8 (U–Å Conjecture 4 Equivalence):** A pair `(n, m)` is a nontrivial 2-cycle of
`arithDeriv` if and only if `n` and `m` are coprime squarefree integers satisfying
`(∑ p ∈ n.primeFactors, 1 / p) * (∑ q ∈ m.primeFactors, 1 / q) = 1`. -/
theorem two_cycle_iff_conj4 (n m : ℕ) :
    (arithDeriv n = m ∧ arithDeriv m = n ∧ n ≠ m) ↔
      (Squarefree n ∧ Squarefree m ∧ Nat.Coprime n m ∧
        (∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)) *
          (∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ)) = 1) := by
  constructor
  · rintro ⟨hnm, hmn, hne⟩
    have hn_per : arithDeriv^[2] n = n := by
      simp [Function.iterate_succ_apply', hnm, hmn]
    have hm_per : arithDeriv^[2] m = m := by
      simp [Function.iterate_succ_apply', hnm, hmn]
    have hn_nfix : arithDeriv n ≠ n := by rw [hnm]; exact hne.symm
    have hm_nfix : arithDeriv m ≠ m := by rw [hmn]; exact hne
    have hn0 : n ≠ 0 := by rintro rfl; exact hn_nfix arithDeriv_zero
    have hm0 : m ≠ 0 := by rintro rfl; exact hm_nfix arithDeriv_zero
    have hsq_n : Squarefree n := by
      rw [squarefree_iff_factorization_le_one hn0]
      intro p hp
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hlt_n : n.factorization p < p :=
        factorization_lt_of_periodic (by omega) hn_per hn_nfix hp
      have hvm : m.factorization p = n.factorization p - 1 := by
        rw [← hnm]
        exact factorization_arithDeriv_of_lt hp (by omega) hlt_n
      have hlt_m : m.factorization p < p :=
        factorization_lt_of_periodic (by omega) hm_per hm_nfix hp
      have hvn : n.factorization p = m.factorization p - 1 := by
        rw [← hmn]
        exact factorization_arithDeriv_of_lt hp (by omega) hlt_m
      omega
    have hsq_m : Squarefree m := by
      rw [squarefree_iff_factorization_le_one hm0]
      intro p hp
      by_contra hgt
      have h2 : 2 ≤ m.factorization p := by omega
      have hlt_m : m.factorization p < p :=
        factorization_lt_of_periodic (by omega) hm_per hm_nfix hp
      have hvn : n.factorization p = m.factorization p - 1 := by
        rw [← hmn]
        exact factorization_arithDeriv_of_lt hp (by omega) hlt_m
      have hlt_n : n.factorization p < p :=
        factorization_lt_of_periodic (by omega) hn_per hn_nfix hp
      have hvm : m.factorization p = n.factorization p - 1 := by
        rw [← hnm]
        exact factorization_arithDeriv_of_lt hp (by omega) hlt_n
      omega
    have hcop : Nat.Coprime n m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hpn : p ∣ n := dvd_trans hpd (Nat.gcd_dvd_left n m)
      have hpm : p ∣ m := dvd_trans hpd (Nat.gcd_dvd_right n m)
      have hvn_pos : 0 < n.factorization p :=
        (hp.dvd_iff_one_le_factorization hn0).mp hpn
      have hvn_le1 : n.factorization p ≤ 1 :=
        (squarefree_iff_factorization_le_one hn0).mp hsq_n p hp
      have hvn1 : n.factorization p = 1 := by omega
      have hvm0 : m.factorization p = 0 := by
        rw [← hnm, factorization_arithDeriv_of_lt hp (by omega) (by have := hp.two_le; omega), hvn1]
      have hvm_pos : 0 < m.factorization p :=
        (hp.dvd_iff_one_le_factorization hm0).mp hpm
      omega
    have hprod : (∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)) *
        (∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ)) = 1 := by
      rw [← logAd_of_squarefree hn0 hsq_n, ← logAd_of_squarefree hm0 hsq_m]
      unfold logAd
      rw [hnm, hmn]
      have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      field_simp
    exact ⟨hsq_n, hsq_m, hcop, hprod⟩
  · rintro ⟨hsq_n, hsq_m, hcop, hprod⟩
    have hn0 : n ≠ 0 := hsq_n.ne_zero
    have hm0 : m ≠ 0 := hsq_m.ne_zero
    have hn1 : n ≠ 1 := by
      rintro rfl
      simp at hprod
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp at hprod
    have hrad_n : rad n = n := rad_eq_self_of_squarefree hn0 hsq_n
    have hrad_m : rad m = m := rad_eq_self_of_squarefree hm0 hsq_m
    have hex_n : excess n = 1 := by
      unfold excess
      rw [hrad_n, Nat.div_self (Nat.pos_of_ne_zero hn0)]
    have hex_m : excess m = 1 := by
      unfold excess
      rw [hrad_m, Nat.div_self (Nat.pos_of_ne_zero hm0)]
    have hdn_eq_B : arithDeriv n = Bfactor n := by
      rw [arithDeriv_eq_excess_mul_Bfactor hn0, hex_n, one_mul]
    have hdm_eq_B : arithDeriv m = Bfactor m := by
      rw [arithDeriv_eq_excess_mul_Bfactor hm0, hex_m, one_mul]
    have hcop_dn : Nat.Coprime (arithDeriv n) n := by
      rw [hdn_eq_B]
      refine coprime_Bfactor_self hn0 fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hle := (squarefree_iff_factorization_le_one hn0).mp hsq_n p hp_prime
      have := hp_prime.two_le
      omega
    have hcop_dm : Nat.Coprime (arithDeriv m) m := by
      rw [hdm_eq_B]
      refine coprime_Bfactor_self hm0 fun p hp ↦ ?_
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have hle := (squarefree_iff_factorization_le_one hm0).mp hsq_m p hp_prime
      have := hp_prime.two_le
      omega
    rw [← logAd_of_squarefree hn0 hsq_n, ← logAd_of_squarefree hm0 hsq_m] at hprod
    unfold logAd at hprod
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hmulQ : (arithDeriv n : ℚ) * (arithDeriv m : ℚ) = (n : ℚ) * (m : ℚ) := by
      have := hprod
      field_simp at this
      linarith
    have hmul : arithDeriv n * arithDeriv m = n * m := by exact_mod_cast hmulQ
    have hdn_dvd_m : arithDeriv n ∣ m :=
      hcop_dn.dvd_of_dvd_mul_left ⟨arithDeriv m, hmul.symm⟩
    have hdm_dvd_n : arithDeriv m ∣ n :=
      hcop_dm.dvd_of_dvd_mul_right ⟨arithDeriv n, by rw [← hmul, mul_comm]⟩
    have hdn_le : arithDeriv n ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdn_dvd_m
    have hdm_le : arithDeriv m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdm_dvd_n
    have hdn_pos : 0 < arithDeriv n := arithDeriv_pos (by omega)
    have hdm_pos : 0 < arithDeriv m := arithDeriv_pos (by omega)
    have hnm : arithDeriv n = m := by
      by_contra hne_nm
      have hlt : arithDeriv n < m := lt_of_le_of_ne hdn_le hne_nm
      have : arithDeriv n * arithDeriv m < m * n :=
        Nat.mul_lt_mul_of_lt_of_le' hlt hdm_le hdm_pos
      nlinarith
    have hmn : arithDeriv m = n := by
      rw [hnm, mul_comm n m] at hmul
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) hmul
    have hne : n ≠ m := by
      rintro rfl
      have h1 : n = 1 := by simpa using hcop
      exact hn1 h1
    exact ⟨hnm, hmn, hne⟩

/-! ### L0.9: Prime-Count and Primorial Lower Bounds for 2-Cycles -/

namespace TwoCycleCert

/-- Fast trial-division primality test, exact for all `n ≤ 277` (since `17^2 = 289 > 277`). -/
def isPrime277 (n : ℕ) : Bool :=
  2 ≤ n && ([2, 3, 5, 7, 11, 13].all fun d ↦ d == n || n % d != 0)

/-- All primes `≤ M` (exact when `M ≤ 277`), in ascending order. -/
def primesUpTo (M : ℕ) : List ℕ :=
  (List.range (M + 1)).filter isPrime277

/-- Scaled integer upper bound on `10^5 * ∑_{p ≤ M} 1 / p` via `1 / p < (10^5 / p + 1) / 10^5`. -/
def scaledRecipUpper (M : ℕ) : ℕ :=
  ((primesUpTo M).map fun p ↦ 100000 / p + 1).sum

private theorem isPrime277_iff {n : ℕ} (hn : n ≤ 277) : isPrime277 n = true ↔ n.Prime := by
  simp only [isPrime277, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_ne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hmf_p)
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_lt : n.minFac ≤ 16 := by nlinarith
    have hmf_mem : n.minFac ∈ ([2, 3, 5, 7, 11, 13] : List ℕ) := by
      have hgt := hmf_p.two_le
      interval_cases n.minFac <;> first | decide | norm_num at hmf_p
    have hcheck := hall n.minFac hmf_mem
    rcases hcheck with heq | hmod
    · exact hmf_ne heq
    · exact hmod (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      omega
    by_cases hdn : d = n
    · exact Or.inl hdn
    · refine Or.inr fun hmod ↦ ?_
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · omega
      · exact hdn h2

private theorem primesUpTo_nodup (M : ℕ) : (primesUpTo M).Nodup :=
  List.Nodup.filter _ List.nodup_range

private theorem mem_primesUpTo_iff {M : ℕ} (hM : M ≤ 277) (p : ℕ) :
    p ∈ primesUpTo M ↔ p ≤ M ∧ p.Prime := by
  simp only [primesUpTo, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hlt, hpr⟩
    have hle : p ≤ M := by omega
    exact ⟨hle, (isPrime277_iff (by omega)).mp hpr⟩
  · rintro ⟨hle, hpr⟩
    exact ⟨by omega, (isPrime277_iff (by omega)).mpr hpr⟩

private theorem primesUpTo_card (M : ℕ) :
    (primesUpTo M).toFinset.card = (primesUpTo M).length :=
  List.toFinset_card_of_nodup (primesUpTo_nodup M)

private theorem finset_inter_union_sdiff (A B : Finset ℕ) : (A ∩ B) ∪ (A \ B) = A := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

private theorem finset_disjoint_inter_sdiff (A B : Finset ℕ) : Disjoint (A ∩ B) (A \ B) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2

/-- For any finite set `S` of primes with `S.card ≤ #(primes ≤ M)` (`1 ≤ M ≤ 277`),
`∑ p ∈ S, 1 / p ≤ ∑_{p ≤ M} 1 / p`. -/
private theorem sum_recip_le_primesUpTo {S : Finset ℕ} {M : ℕ} (hM1 : 1 ≤ M) (hM2 : M ≤ 277)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcard : S.card ≤ (primesUpTo M).length) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ≤ ∑ p ∈ (primesUpTo M).toFinset, (1 : ℚ) / (p : ℚ) := by
  have hPcard0 : (primesUpTo M).toFinset.card = (primesUpTo M).length := primesUpTo_card M
  have hPmem : ∀ p, p ∈ (primesUpTo M).toFinset ↔ p ≤ M ∧ p.Prime := fun p ↦ by
    rw [List.mem_toFinset, mem_primesUpTo_iff hM2]
  generalize (primesUpTo M).toFinset = P at hPcard0 hPmem ⊢
  have hS_split : S = (S ∩ P) ∪ (S \ P) := (finset_inter_union_sdiff S P).symm
  have hP_split : P = (S ∩ P) ∪ (P \ S) := by
    rw [Finset.inter_comm]; exact (finset_inter_union_sdiff P S).symm
  have hdisj_S : Disjoint (S ∩ P) (S \ P) := finset_disjoint_inter_sdiff S P
  have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
    rw [Finset.inter_comm]; exact finset_disjoint_inter_sdiff P S
  have hcard_diff : (S \ P).card ≤ (P \ S).card := by
    have h1 : S.card = (S ∩ P).card + (S \ P).card := by
      rw [← Finset.card_union_of_disjoint hdisj_S, ← hS_split]
    have h2 : P.card = (S ∩ P).card + (P \ S).card := by
      rw [← Finset.card_union_of_disjoint hdisj_P, ← hP_split]
    omega
  have hMQ : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
  have hS_ub : ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ) ≤ ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by
    calc
      ∑ q ∈ S \ P, (1 : ℚ) / (q : ℚ)
        ≤ ∑ _q ∈ S \ P, (1 : ℚ) / (M : ℚ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
          have hqP : q ∉ P := (Finset.mem_sdiff.mp hq).2
          have hqp : q.Prime := hprime q hqS
          have hqgt : M < q := by
            by_contra hle
            exact hqP ((hPmem q).mpr ⟨by omega, hqp⟩)
          have hqQ : (M : ℚ) ≤ (q : ℚ) := by exact_mod_cast le_of_lt hqgt
          exact one_div_le_one_div_of_le hMQ hqQ
      _ = ((S \ P).card : ℚ) * ((1 : ℚ) / (M : ℚ)) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hP_lb : ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ)) ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
    calc
      ((P \ S).card : ℚ) * ((1 : ℚ) / (M : ℚ))
        = ∑ _p ∈ P \ S, (1 : ℚ) / (M : ℚ) := (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ∑ p ∈ P \ S, (1 : ℚ) / (p : ℚ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have ⟨hple, hpp⟩ := (hPmem p).mp (Finset.mem_sdiff.mp hp).1
          have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hpp.pos
          have hpleQ : (p : ℚ) ≤ (M : ℚ) := by exact_mod_cast hple
          exact one_div_le_one_div_of_le hpQ hpleQ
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

/-- Upper bound `∑_{p ≤ M} 1 / p ≤ scaledRecipUpper M / 100000`. -/
private theorem sum_recip_primesUpTo_le_scaled {M : ℕ} (hM : M ≤ 277) :
    ∑ p ∈ (primesUpTo M).toFinset, (1 : ℚ) / (p : ℚ) ≤
      (scaledRecipUpper M : ℚ) / 100000 := by
  have hsum : ∑ p ∈ (primesUpTo M).toFinset, (1 : ℚ) / (p : ℚ) ≤
      ∑ p ∈ (primesUpTo M).toFinset, (((100000 / p + 1 : ℕ) : ℚ) / 100000) := by
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hpp : p.Prime := ((mem_primesUpTo_iff hM p).mp (List.mem_toFinset.mp hp)).2
    have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hpp.pos
    rw [div_le_div_iff₀ hpQ (by norm_num)]
    have hnat : 100000 < p * (100000 / p + 1) := by
      have hdm := Nat.div_add_mod 100000 p
      have hmod := Nat.mod_lt 100000 hpp.pos
      nlinarith
    have hQ : (100000 : ℚ) < (p : ℚ) * ((100000 / p + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
    linarith
  refine le_trans hsum ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have heq : ∑ p ∈ (primesUpTo M).toFinset, ((100000 / p + 1 : ℕ) : ℚ) =
      (scaledRecipUpper M : ℚ) := by
    unfold scaledRecipUpper
    rw [← Nat.cast_sum]
    congr 1
    exact List.sum_toFinset _ (primesUpTo_nodup M)
  exact le_of_eq heq

/-- For any finite set `S` of primes with `#(primes ≤ M) ≤ S.card` (`1 ≤ M ≤ 277`),
`(primesUpTo M).prod ≤ ∏ p ∈ S, p`. -/
private theorem primorial_le_prod {S : Finset ℕ} {M : ℕ} (hM1 : 1 ≤ M) (hM2 : M ≤ 277)
    (hprime : ∀ p ∈ S, p.Prime)
    (hcard : (primesUpTo M).length ≤ S.card) :
    (primesUpTo M).prod ≤ ∏ p ∈ S, p := by
  set P := (primesUpTo M).toFinset
  have hPcard : P.card = (primesUpTo M).length := primesUpTo_card M
  have hS_split : S = (S ∩ P) ∪ (S \ P) := (finset_inter_union_sdiff S P).symm
  have hP_split : P = (S ∩ P) ∪ (P \ S) := by
    rw [Finset.inter_comm]; exact (finset_inter_union_sdiff P S).symm
  have hdisj_S : Disjoint (S ∩ P) (S \ P) := finset_disjoint_inter_sdiff S P
  have hdisj_P : Disjoint (S ∩ P) (P \ S) := by
    rw [Finset.inter_comm]; exact finset_disjoint_inter_sdiff P S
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
        exact ((mem_primesUpTo_iff hM2 p).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)).1
      _ = M ^ (P \ S).card := by simp
  have hS_lb : M ^ (S \ P).card ≤ ∏ q ∈ S \ P, q := by
    calc
      M ^ (S \ P).card = ∏ _q ∈ S \ P, M := by simp
      _ ≤ ∏ q ∈ S \ P, q := by
        refine Finset.prod_le_prod' fun q hq ↦ ?_
        have hqS : q ∈ S := (Finset.mem_sdiff.mp hq).1
        have hqP : q ∉ P := (Finset.mem_sdiff.mp hq).2
        have hqp : q.Prime := hprime q hqS
        by_contra hlt
        have : q ∈ primesUpTo M := (mem_primesUpTo_iff hM2 q).mpr ⟨by omega, hqp⟩
        exact hqP (List.mem_toFinset.mpr this)
  have hpow_le : M ^ (P \ S).card ≤ M ^ (S \ P).card := Nat.pow_le_pow_right hM1 hcard_diff
  have hdiff_le : ∏ p ∈ P \ S, p ≤ ∏ q ∈ S \ P, q := le_trans hP_ub (le_trans hpow_le hS_lb)
  have hPprod : (primesUpTo M).prod = ∏ p ∈ P, p := by
    simpa [Function.comp_def] using (List.prod_toFinset (f := id) (primesUpTo_nodup M)).symm
  rw [hPprod]
  calc
    ∏ p ∈ P, p
      = (∏ p ∈ S ∩ P, p) * ∏ p ∈ P \ S, p := by
          rw [← Finset.prod_union hdisj_P, ← hP_split]
    _ ≤ (∏ p ∈ S ∩ P, p) * ∏ q ∈ S \ P, q := Nat.mul_le_mul_left _ hdiff_le
    _ = ∏ p ∈ S, p := by
          rw [← Finset.prod_union hdisj_S, ← hS_split]

private theorem primes271_len : (primesUpTo 271).length = 58 := by decide
private theorem primes271_recip : scaledRecipUpper 271 < 200000 := by decide
private theorem primes277_len : (primesUpTo 277).length = 59 := by decide
private theorem primes139_len : (primesUpTo 139).length = 34 := by decide
private theorem primes139_recip : scaledRecipUpper 139 < 188000 := by decide
private theorem primes149_len : (primesUpTo 149).length = 35 := by decide

private theorem primes277_prod_gt_max :
    (296 * 10 ^ 54) ^ 2 < (primesUpTo 277).prod := by decide

private theorem primes277_prod_gt_min :
    188 * (216 * 10 ^ 54) ^ 2 < 100 * (primesUpTo 277).prod := by decide

private theorem primes149_prod_gt :
    216 * 10 ^ 54 < (primesUpTo 149).prod := by decide

end TwoCycleCert

/-- **L0.9 (Prime Count):** Every nontrivial 2-cycle `(n, m)` uses at least `59` distinct primes. -/
theorem two_cycle_omega_ge_59 {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hne : n ≠ m) : 59 ≤ (n * m).primeFactors.card := by
  obtain ⟨hsq_n, hsq_m, hcop, hprod⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hn0 : n ≠ 0 := hsq_n.ne_zero
  have hm0 : m ≠ 0 := hsq_m.ne_zero
  set Ln := ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ)
  set Lm := ∑ q ∈ m.primeFactors, (1 : ℚ) / (q : ℚ)
  have hLn_eq : Ln = logAd n := (logAd_of_squarefree hn0 hsq_n).symm
  have hLm_eq : Lm = logAd m := (logAd_of_squarefree hm0 hsq_m).symm
  have hLn_pos : 0 < Ln := by
    rw [hLn_eq]
    have hn2 : 2 ≤ n := by
      by_contra h
      have h1 : n = 1 := by omega
      subst h1; simp [Ln] at hprod
    exact logAd_pos hn2
  have hLn_ne1 : Ln ≠ 1 := by
    intro h1
    rw [hLn_eq] at h1
    unfold logAd at h1
    rw [hnm, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hn0)] at h1
    exact hne (by exact_mod_cast h1.symm)
  -- Strict AM-GM: `Ln + Lm > 2` since `Ln * Lm = 1` and `Ln ≠ 1`
  have hsum_gt2 : (2 : ℚ) < Ln + Lm := by
    have hsq : (0 : ℚ) < (Ln - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hLn_ne1)
    have hmul : (Ln + Lm - 2) * Ln = (Ln - 1) ^ 2 := by
      calc
        (Ln + Lm - 2) * Ln = Ln ^ 2 + Ln * Lm - 2 * Ln := by ring
        _ = Ln ^ 2 + 1 - 2 * Ln := by rw [hprod]
        _ = (Ln - 1) ^ 2 := by ring
    nlinarith
  -- Disjoint union of prime factors
  have hdisj : Disjoint n.primeFactors m.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpn hpm
    have hp := Nat.prime_of_mem_primeFactors hpn
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpm))
  have hunion : (n * m).primeFactors = n.primeFactors ∪ m.primeFactors :=
    Nat.primeFactors_mul hn0 hm0
  have htot : ∑ p ∈ (n * m).primeFactors, (1 : ℚ) / (p : ℚ) = Ln + Lm := by
    rw [hunion, Finset.sum_union hdisj]
  -- If `card ≤ 58`, then `∑ 1 / p ≤ ∑_{p ≤ 271} 1 / p < 2`, contradiction!
  by_contra hlt
  have hle58 : (n * m).primeFactors.card ≤ (TwoCycleCert.primesUpTo 271).length := by
    rw [TwoCycleCert.primes271_len]; omega
  have hle1 := TwoCycleCert.sum_recip_le_primesUpTo (by omega : 1 ≤ 271) (by omega : 271 ≤ 277)
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hle58
  have hle2 := TwoCycleCert.sum_recip_primesUpTo_le_scaled (by omega : 271 ≤ 277)
  have hlt2 : (TwoCycleCert.scaledRecipUpper 271 : ℚ) / 100000 < 2 := by
    have hnat := TwoCycleCert.primes271_recip
    have hQ : (TwoCycleCert.scaledRecipUpper 271 : ℚ) < 200000 := by exact_mod_cast hnat
    linarith
  linarith

/-- **L0.9 (Primorial Product Bound):** Every nontrivial 2-cycle `(n, m)` satisfies
`277# ≤ n * m`. -/
theorem two_cycle_prod_ge_primorial_277 {n m : ℕ} (hnm : arithDeriv n = m)
    (hmn : arithDeriv m = n) (hne : n ≠ m) :
    (TwoCycleCert.primesUpTo 277).prod ≤ n * m := by
  obtain ⟨hsq_n, hsq_m, _, _⟩ := (two_cycle_iff_conj4 n m).mp ⟨hnm, hmn, hne⟩
  have hcard : (TwoCycleCert.primesUpTo 277).length ≤ (n * m).primeFactors.card := by
    rw [TwoCycleCert.primes277_len]
    exact two_cycle_omega_ge_59 hnm hmn hne
  have hprim := TwoCycleCert.primorial_le_prod (by omega : 1 ≤ 277) (by omega : 277 ≤ 277)
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hcard
  have hrad_le : ∏ p ∈ (n * m).primeFactors, p ≤ n * m :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hsq_n.ne_zero)
      (Nat.pos_of_ne_zero hsq_m.ne_zero)) (rad_dvd (mul_ne_zero hsq_n.ne_zero hsq_m.ne_zero))
  exact le_trans hprim hrad_le

/-- **L0.9 (Max Element Bound):** Every nontrivial 2-cycle `(n, m)` satisfies
`2.96 × 10^56 < max n m`. -/
theorem two_cycle_max_gt {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hne : n ≠ m) : 296 * 10 ^ 54 < max n m := by
  have hprod := two_cycle_prod_ge_primorial_277 hnm hmn hne
  have hgt := TwoCycleCert.primes277_prod_gt_max
  have hle : n * m ≤ max n m * max n m := Nat.mul_le_mul (le_max_left n m) (le_max_right n m)
  have hsq : (296 * 10 ^ 54) ^ 2 < max n m ^ 2 := by
    have hle' : n * m ≤ max n m ^ 2 := by simpa [sq] using hle
    exact lt_of_lt_of_le hgt (le_trans hprod hle')
  by_contra h
  have hle' : max n m ≤ 296 * 10 ^ 54 := Nat.le_of_not_lt h
  have hle2 : max n m ^ 2 ≤ (296 * 10 ^ 54) ^ 2 := Nat.pow_le_pow_left hle' 2
  exact lt_irrefl _ (lt_of_lt_of_le hsq hle2)

/-- **L0.9 (Min Element Bound):** Every nontrivial 2-cycle `(n, m)` satisfies
`2.16 × 10^56 < min n m` (hence both `n` and `m` exceed `10^56`). -/
theorem two_cycle_min_gt {n m : ℕ} (hnm : arithDeriv n = m) (hmn : arithDeriv m = n)
    (hne : n ≠ m) : 216 * 10 ^ 54 < min n m := by
  suffices h : ∀ a b, arithDeriv a = b → arithDeriv b = a → a ≠ b → 216 * 10 ^ 54 < a by
    exact lt_min (h n m hnm hmn hne) (h m n hmn hnm hne.symm)
  intro a b hab hba hne_ab
  obtain ⟨hsq_a, _, _, _⟩ := (two_cycle_iff_conj4 a b).mp ⟨hab, hba, hne_ab⟩
  have ha0 : a ≠ 0 := hsq_a.ne_zero
  by_cases hcard : 35 ≤ a.primeFactors.card
  · have hlen : (TwoCycleCert.primesUpTo 149).length ≤ a.primeFactors.card := by
      rw [TwoCycleCert.primes149_len]; exact hcard
    have hprim := TwoCycleCert.primorial_le_prod (by omega : 1 ≤ 149) (by omega : 149 ≤ 277)
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hlen
    have hrad_le : ∏ p ∈ a.primeFactors, p ≤ a :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (rad_dvd ha0)
    have hgt := TwoCycleCert.primes149_prod_gt
    exact lt_of_lt_of_le hgt (le_trans hprim hrad_le)
  · have hle34 : a.primeFactors.card ≤ (TwoCycleCert.primesUpTo 139).length := by
      rw [TwoCycleCert.primes139_len]; omega
    have hsum1 := TwoCycleCert.sum_recip_le_primesUpTo (by omega : 1 ≤ 139) (by omega : 139 ≤ 277)
      (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hle34
    have hsum2 := TwoCycleCert.sum_recip_primesUpTo_le_scaled (by omega : 139 ≤ 277)
    have hlt188 : (TwoCycleCert.scaledRecipUpper 139 : ℚ) / 100000 < 188 / 100 := by
      have hQ : (TwoCycleCert.scaledRecipUpper 139 : ℚ) < 188000 := by
        exact_mod_cast TwoCycleCert.primes139_recip
      linarith
    have hL_lt : logAd a < 188 / 100 := by
      rw [logAd_of_squarefree ha0 hsq_a]
      linarith
    have hb_lt : 100 * b < 188 * a := by
      unfold logAd at hL_lt
      rw [hab] at hL_lt
      have haQ : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)
      rw [div_lt_div_iff₀ haQ (by norm_num)] at hL_lt
      have hnat : b * 100 < 188 * a := by exact_mod_cast hL_lt
      linarith
    have hprod := two_cycle_prod_ge_primorial_277 hab hba hne_ab
    have hgt := TwoCycleCert.primes277_prod_gt_min
    have hsq : 188 * (216 * 10 ^ 54) ^ 2 < 188 * a ^ 2 := by
      calc
        188 * (216 * 10 ^ 54) ^ 2 < 100 * (TwoCycleCert.primesUpTo 277).prod := hgt
        _ ≤ 100 * (a * b) := Nat.mul_le_mul_left 100 hprod
        _ = a * (100 * b) := by ring
        _ < a * (188 * a) := Nat.mul_lt_mul_of_pos_left hb_lt (Nat.pos_of_ne_zero ha0)
        _ = 188 * a ^ 2 := by ring
    by_contra h
    have hle : a ≤ 216 * 10 ^ 54 := Nat.le_of_not_lt h
    have hle2 : 188 * a ^ 2 ≤ 188 * (216 * 10 ^ 54) ^ 2 :=
      Nat.mul_le_mul_left 188 (Nat.pow_le_pow_left hle 2)
    exact lt_irrefl _ (lt_of_lt_of_le hsq hle2)

end LeanLab.A003415
