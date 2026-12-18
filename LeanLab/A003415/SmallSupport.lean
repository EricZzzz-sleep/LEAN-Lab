import LeanLab.A003415.Valuations

/-!
# Bridge B: Small-Support Exclusion Theorems (`ω ≤ 2`, `|S| ≤ 3`, and `|S| ≤ 4`)

This file formalizes the unconditional Bridge B theorems from `notes/proofs.md` §7:

* **Theorem 7.2 (`exists_omega_ge_three`):** No reduced cycle has `ω(n_i) ≤ 2` for every element;
  equivalently, every nontrivial cycle contains an element with at least `3` distinct prime factors.
* **Corollary 7.3 (`four_le_support_card`):** Every reduced cycle uses at least `4` distinct primes.
* **Lemma 7.4 (`exists_creation_step`) & Proposition 7.6:** The Creation Inequality `p^{c_p} ∣ B_j`
  and sharp `|S| = 4` creation bounds.
* **Theorem 7.7 (`five_le_support_card`):** No reduced cycle uses `4` distinct primes; equivalently,
  every nontrivial cycle of the arithmetic derivative uses at least `5` distinct primes
  (`5 ≤ C.support.card`), proved purely by hand with zero computer search.
-/

namespace LeanLab.A003415

namespace ReducedCycle

variable (C : ReducedCycle)

/-! ### Cycle indexing and support helpers -/

theorem seq_mod (i : ℕ) : C.seq i = C.seq (i % C.k) := by
  have hdiv : i = i % C.k + C.k * (i / C.k) := (Nat.mod_add_div i C.k).symm
  have hper_mul : ∀ t j, C.seq (j + C.k * t) = C.seq j := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => intro j; rw [Nat.mul_succ, ← add_assoc, C.periodic, iht]
  conv_lhs => rw [hdiv]
  exact hper_mul _ _

/-- Predecessor index modulo `C.k`. -/
def pred (i : ℕ) : ℕ :=
  if i = 0 then C.k - 1 else i - 1

theorem pred_lt {i : ℕ} (hi : i < C.k) : C.pred i < C.k := by
  unfold pred
  have hk := C.hk
  split_ifs <;> omega

theorem seq_pred_succ {i : ℕ} (hi : i < C.k) : C.seq (C.pred i + 1) = C.seq i := by
  unfold pred
  have hk := C.hk
  split_ifs with h0
  · subst h0
    have hck : C.k - 1 + 1 = C.k := by omega
    rw [hck]
    simpa using C.periodic 0
  · have : i - 1 + 1 = i := by omega
    rw [this]

theorem pred_inj {i j : ℕ} (hi : i < C.k) (hj : j < C.k) (heq : C.pred i = C.pred j) :
    i = j := by
  unfold pred at heq
  have hk := C.hk
  split_ifs at heq <;> omega

theorem primeFactors_subset_support (i : ℕ) : (C.seq i).primeFactors ⊆ C.support := by
  rw [C.seq_mod i]
  have hk0 : 0 < C.k := by have := C.hk; omega
  exact (C.primeFactors_ssubset_support (i % C.k) (Nat.mod_lt i hk0)).subset

theorem one_le_maxVal {p : ℕ} (hp : p ∈ C.support) : 1 ≤ C.maxVal p := by
  simp only [support, Finset.mem_biUnion, Finset.mem_range] at hp
  obtain ⟨i, hi, hmem⟩ := hp
  have hpos : 1 ≤ (C.seq i).factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hmem))
  exact le_trans hpos (C.le_maxVal hi p)

theorem maxVal_lt_prime {p : ℕ} (hp : p.Prime) : C.maxVal p < p := by
  unfold maxVal
  have hne : (Finset.range C.k).Nonempty := ⟨0, Finset.mem_range.mpr (by have := C.hk; omega)⟩
  rw [Finset.sup_lt_iff hp.pos]
  intro i _
  exact C.factorization_lt_prime i hp

theorem exists_maxVal_attained (p : ℕ) :
    ∃ i < C.k, (C.seq i).factorization p = C.maxVal p := by
  have hne : (Finset.range C.k).Nonempty := ⟨0, Finset.mem_range.mpr (by have := C.hk; omega)⟩
  obtain ⟨i, hi_mem, hi_eq⟩ :=
    Finset.exists_mem_eq_sup (Finset.range C.k) hne (fun j ↦ (C.seq j).factorization p)
  exact ⟨i, Finset.mem_range.mp hi_mem, hi_eq.symm⟩

/-! ### Lemma 7.4: Creation Inequality -/

/-- **Lemma 7.4 (Creation Step):** Every prime `p ∈ C.support` reaches its cycle maximum
`C.maxVal p` directly from `0`: there is `j < C.k` with `v_p(seq j) = 0` and
`p ^ (C.maxVal p) ∣ Bfactor (seq j)`. -/
theorem exists_creation_step {p : ℕ} (hp : p ∈ C.support) :
    ∃ j < C.k, (C.seq j).factorization p = 0 ∧ p ^ C.maxVal p ∣ Bfactor (C.seq j) := by
  have hp_prime : p.Prime := C.prime_of_mem_support hp
  obtain ⟨i, hi, hmax⟩ := C.exists_maxVal_attained p
  have hv0 : (C.seq (C.pred i)).factorization p = 0 := by
    by_contra hne0
    have hpos : 0 < (C.seq (C.pred i)).factorization p := Nat.pos_of_ne_zero hne0
    have hsucc := C.factorization_succ (C.pred i) hp_prime hpos
    rw [C.seq_pred_succ hi, hmax] at hsucc
    have hle := C.le_maxVal (C.pred_lt hi) p
    omega
  refine ⟨C.pred i, C.pred_lt hi, hv0, ?_⟩
  have hndvd_seq : ¬ p ∣ C.seq (C.pred i) := by
    intro hd
    have := (hp_prime.dvd_iff_one_le_factorization (C.ne_zero (C.pred i))).mp hd
    omega
  have hndvd_ex : ¬ p ∣ excess (C.seq (C.pred i)) := fun hd ↦
    hndvd_seq (dvd_trans hd ⟨rad (C.seq (C.pred i)), (excess_mul_rad (C.ne_zero _)).symm⟩)
  have hcop_ex : Nat.Coprime (p ^ C.maxVal p) (excess (C.seq (C.pred i))) :=
    (hp_prime.coprime_iff_not_dvd.mpr hndvd_ex).pow_left _
  have hdvd_next : p ^ C.maxVal p ∣ C.seq i := by
    rw [← hmax]
    exact Nat.ordProj_dvd (C.seq i) p
  rw [← C.seq_pred_succ hi, C.step, arithDeriv_eq_excess_mul_Bfactor (C.ne_zero _)] at hdvd_next
  exact hcop_ex.dvd_of_dvd_mul_left hdvd_next

/-! ### Part 1: Theorem 7.2 (`ω ≤ 2` exclusion) and Corollary 7.3 (`|S| ≥ 4`) -/

private theorem eq_pow_of_primeFactors_card_one {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hcard : n.primeFactors.card = 1) :
    ∃ x a, x.Prime ∧ 2 ≤ a ∧ n = x ^ a := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hx_mem : x ∈ n.primeFactors := by rw [hx]; simp
  have hx_prime : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
  have hprod : n = x ^ n.factorization x := by
    have := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hx, Finset.prod_singleton] at this
    exact this.symm
  have ha_pos : 0 < n.factorization x :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hx_mem))
  have ha2 : 2 ≤ n.factorization x := by
    by_contra hlt
    have ha1 : n.factorization x = 1 := by omega
    rw [ha1, pow_one] at hprod
    exact hnp (hprod ▸ hx_prime)
  exact ⟨x, n.factorization x, hx_prime, ha2, hprod⟩

private theorem eq_pow_mul_pow_of_primeFactors_card_two {n : ℕ} (hn : 2 ≤ n)
    (hcard : n.primeFactors.card = 2) :
    ∃ x y a b, x.Prime ∧ y.Prime ∧ x ≠ y ∧ 1 ≤ a ∧ 1 ≤ b ∧ n = x ^ a * y ^ b := by
  obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
  have hx_mem : x ∈ n.primeFactors := by rw [hpair]; simp
  have hy_mem : y ∈ n.primeFactors := by rw [hpair]; simp
  have hx_prime : x.Prime := Nat.prime_of_mem_primeFactors hx_mem
  have hy_prime : y.Prime := Nat.prime_of_mem_primeFactors hy_mem
  have hprod : n = x ^ n.factorization x * y ^ n.factorization y := by
    have := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hpair, Finset.prod_pair hxy] at this
    exact this.symm
  exact ⟨x, y, n.factorization x, n.factorization y, hx_prime, hy_prime, hxy,
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hx_mem)),
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hy_mem)), hprod⟩

private theorem omega_le_two_cases (hcard : ∀ i, (C.seq i).primeFactors.card ≤ 2) (i : ℕ) :
    (∃ x a, x.Prime ∧ 2 ≤ a ∧ a < x ∧ C.seq i = x ^ a) ∨
    (∃ x y a, x.Prime ∧ y.Prime ∧ x ≠ y ∧ 1 ≤ a ∧ a < x ∧ C.seq i = x ^ a * y) := by
  have hpos : 0 < (C.seq i).primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (C.ge_two i))
  have hle := hcard i
  rcases (by omega : (C.seq i).primeFactors.card = 1 ∨ (C.seq i).primeFactors.card = 2) with
    h1 | h2
  · obtain ⟨x, a, hx, ha2, heq⟩ := eq_pow_of_primeFactors_card_one (C.ge_two i) (C.not_prime i) h1
    have hax : a < x := by
      have hlt := C.factorization_lt_prime i hx
      rw [heq, hx.factorization_pow, Finsupp.single_eq_same] at hlt
      exact hlt
    exact Or.inl ⟨x, a, hx, ha2, hax, heq⟩
  · obtain ⟨x, y, a, b, hx, hy, hxy, ha1, hb1, heq⟩ :=
      eq_pow_mul_pow_of_primeFactors_card_two (C.ge_two i) h2
    have hvx : (C.seq i).factorization x = a := by
      rw [heq, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero),
        Finsupp.add_apply, hx.factorization_pow, hy.factorization_pow,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hxy, add_zero]
    have hvy : (C.seq i).factorization y = b := by
      rw [heq, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) (pow_ne_zero _ hy.ne_zero),
        Finsupp.add_apply, hx.factorization_pow, hy.factorization_pow,
        Finsupp.single_eq_of_ne hxy.symm, Finsupp.single_eq_same, zero_add]
    have hax : a < x := hvx ▸ C.factorization_lt_prime i hx
    have hby : b < y := hvy ▸ C.factorization_lt_prime i hy
    have hone : a = 1 ∨ b = 1 := by
      by_contra hboth
      have ha2 : 2 ≤ a := by omega
      have hb2 : 2 ≤ b := by omega
      have hx_next : x ∈ (C.seq (i + 1)).primeFactors := by
        have hsucc := C.factorization_succ i hx (by omega)
        rw [hvx] at hsucc
        exact (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (i + 1))).2
          ⟨hx, (hx.dvd_iff_one_le_factorization (C.ne_zero _)).mpr (by omega)⟩
      have hy_next : y ∈ (C.seq (i + 1)).primeFactors := by
        have hsucc := C.factorization_succ i hy (by omega)
        rw [hvy] at hsucc
        exact (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (i + 1))).2
          ⟨hy, (hy.dvd_iff_one_le_factorization (C.ne_zero _)).mpr (by omega)⟩
      obtain ⟨q, hq, hqdvd, hqndvd⟩ := exists_prime_dvd_arithDeriv_not_dvd (C.ge_two i)
        (C.not_prime i) fun _ hp ↦ C.factorization_lt_prime i (Nat.prime_of_mem_primeFactors hp)
      have hq_next : q ∈ (C.seq (i + 1)).primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (i + 1))).2 ⟨hq, C.step i ▸ hqdvd⟩
      have hqx : q ≠ x := fun h ↦ hqndvd (by
        rw [h, heq]; exact dvd_mul_of_dvd_left (dvd_pow_self x (by omega)) _)
      have hqy : q ≠ y := fun h ↦ hqndvd (by
        rw [h, heq]; exact dvd_mul_of_dvd_right (dvd_pow_self y (by omega)) _)
      have hsub : ({x, y, q} : Finset ℕ) ⊆ (C.seq (i + 1)).primeFactors := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> assumption
      have hcard3 : ({x, y, q} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hqy.symm]
        simp [hxy, hqx.symm]
      have := Finset.card_le_card hsub
      have := hcard (i + 1)
      omega
    rcases hone with rfl | rfl
    · exact Or.inr ⟨y, x, b, hy, hx, hxy.symm, hb1, hby, by simpa [mul_comm] using heq⟩
    · exact Or.inr ⟨x, y, a, hx, hy, hxy, ha1, hax, by simpa using heq⟩

private theorem logAd_pow_prime {x a : ℕ} (hx : x.Prime) :
    logAd (x ^ a) = (a : ℚ) / (x : ℚ) := by
  unfold logAd
  rw [arithDeriv_prime_pow hx]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hxQ : (x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne_zero
    have hpow : (x : ℚ) ^ a = (x : ℚ) ^ (a - 1) * (x : ℚ) := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    push_cast
    rw [hpow]
    field_simp

private theorem logAd_pow_mul_prime {x y a : ℕ} (hx : x.Prime) (hy : y.Prime) :
    logAd (x ^ a * y) = (a : ℚ) / (x : ℚ) + 1 / (y : ℚ) := by
  rw [logAd_mul (pow_ne_zero a hx.ne_zero) hy.ne_zero, logAd_pow_prime hx]
  congr 1
  unfold logAd
  rw [arithDeriv_prime hy]
  simp

private theorem pred_of_logAd_gt_one (hcard : ∀ i, (C.seq i).primeFactors.card ≤ 2)
    {i : ℕ} (hi : i < C.k) (hgt : 1 < logAd (C.seq i)) :
    logAd (C.seq (C.pred i)) < 1 ∧ logAd (C.seq (C.pred i)) * logAd (C.seq i) < 1 := by
  -- Step 1: Identify `C.seq i = x ^ a * y` with `y < x` and `2 ≤ a < x`.
  obtain ⟨x, y, a, hx, hy, hxy, ha1, hax, heq_i⟩ :
      ∃ x y a, x.Prime ∧ y.Prime ∧ x ≠ y ∧ 1 ≤ a ∧ a < x ∧ C.seq i = x ^ a * y := by
    rcases C.omega_le_two_cases hcard i with ⟨x, a, hx, _, hax, heq⟩ | h2
    · rw [heq, logAd_pow_prime hx] at hgt
      have hxQ : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx.pos
      have haxQ : (a : ℚ) < (x : ℚ) := by exact_mod_cast hax
      rw [one_lt_div hxQ] at hgt
      linarith
    · exact h2
  have hLi : logAd (C.seq i) = (a : ℚ) / (x : ℚ) + 1 / (y : ℚ) := by
    rw [heq_i, logAd_pow_mul_prime hx hy]
  have hxQ : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx.pos
  have hyQ : (0 : ℚ) < (y : ℚ) := Nat.cast_pos.mpr hy.pos
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_eq1 : a = 1 := by omega
    rw [hLi, ha_eq1] at hgt
    have hx2 := hx.two_le
    have hy2 := hy.two_le
    have hsum_le : (1 : ℚ) / (x : ℚ) + 1 / (y : ℚ) ≤ 1 / 2 + 1 / 3 := by
      have hxy3 : (2 ≤ x ∧ 3 ≤ y) ∨ (3 ≤ x ∧ 2 ≤ y) := by omega
      rcases hxy3 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1Q : (1 : ℚ) / (x : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)
        have h2Q : (1 : ℚ) / (y : ℚ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2)
        linarith
      · have h1Q : (1 : ℚ) / (x : ℚ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h1)
        have h2Q : (1 : ℚ) / (y : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h2)
        linarith
    simp only [Nat.cast_one] at hgt
    linarith
  have hnat_ineq : x * y < a * y + x := by
    have h1 : (1 : ℚ) < (a : ℚ) / (x : ℚ) + 1 / (y : ℚ) := hLi ▸ hgt
    have hmul : (x : ℚ) * (y : ℚ) < (a : ℚ) * (y : ℚ) + (x : ℚ) := by
      field_simp at h1
      linarith
    exact_mod_cast hmul
  have hyx : y < x := by nlinarith only [hnat_ineq, hax, hx.two_le, hy.two_le]
  have hLi_ub : logAd (C.seq i) < 1 + 1 / (y : ℚ) := by
    rw [hLi]
    have : (a : ℚ) / (x : ℚ) < 1 := by
      rw [div_lt_one hxQ]; exact_mod_cast hax
    linarith
  -- Step 2: Analyze the predecessor `m = C.seq (C.pred i)` with `arithDeriv m = x ^ a * y`.
  set j := C.pred i
  have hstep_j : arithDeriv (C.seq j) = x ^ a * y := by
    rw [← C.step j, C.seq_pred_succ hi, heq_i]
  have hfac_i_x : (C.seq i).factorization x = a := by
    rw [heq_i, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) hy.ne_zero, Finsupp.add_apply,
      hx.factorization_pow, hy.factorization, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hxy, add_zero]
  have hfac_i_y : (C.seq i).factorization y = 1 := by
    rw [heq_i, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) hy.ne_zero, Finsupp.add_apply,
      hx.factorization_pow, hy.factorization, Finsupp.single_eq_of_ne hxy.symm,
      Finsupp.single_eq_same, zero_add]
  -- Show `v_x(C.seq j) = 0` (cannot descend from `a + 1`)
  have hvx0 : (C.seq j).factorization x = 0 := by
    by_contra hne0
    have hpos : 0 < (C.seq j).factorization x := Nat.pos_of_ne_zero hne0
    have hsucc := C.factorization_succ j hx hpos
    rw [C.seq_pred_succ hi, hfac_i_x] at hsucc
    have hvx_j : (C.seq j).factorization x = a + 1 := by omega
    rcases C.omega_le_two_cases hcard j with ⟨z, b, hz, _, _, heq_j⟩ |
      ⟨z, u, b, hz, hu, hzu, _, _, heq_j⟩
    · have hzx : z = x := by
        have hx_dvd : x ∣ z ^ b := by
          rw [← heq_j]
          exact (hx.dvd_iff_one_le_factorization (C.ne_zero j)).mpr (by omega)
        exact ((Nat.prime_dvd_prime_iff_eq hx hz).mp (hx.dvd_of_dvd_pow hx_dvd)).symm
      subst z
      have hba : b = a + 1 := by
        rw [heq_j, hx.factorization_pow, Finsupp.single_eq_same] at hvx_j
        exact hvx_j
      subst b
      rw [heq_j, arithDeriv_prime_pow hx] at hstep_j
      simp only [Nat.add_sub_cancel] at hstep_j
      have hya : a + 1 = y := by
        rw [mul_comm] at hstep_j
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hx.pos a) hstep_j
      nlinarith only [hnat_ineq, hya, hyx, hy.two_le]
    · have hzx : z = x := by
        have hx_dvd : x ∣ z ^ b * u := by
          rw [← heq_j]
          exact (hx.dvd_iff_one_le_factorization (C.ne_zero j)).mpr (by omega)
        rcases hx.dvd_mul.mp hx_dvd with h1 | h2
        · exact ((Nat.prime_dvd_prime_iff_eq hx hz).mp (hx.dvd_of_dvd_pow h1)).symm
        · have hux : u = x := ((Nat.prime_dvd_prime_iff_eq hx hu).mp h2).symm
          subst u
          rw [heq_j, Nat.factorization_mul (pow_ne_zero _ hz.ne_zero) hx.ne_zero,
            Finsupp.add_apply, hz.factorization_pow, hx.factorization,
            Finsupp.single_eq_of_ne hzu.symm, Finsupp.single_eq_same, zero_add] at hvx_j
          omega
      subst z
      have hba : b = a + 1 := by
        rw [heq_j, Nat.factorization_mul (pow_ne_zero _ hx.ne_zero) hu.ne_zero, Finsupp.add_apply,
          hx.factorization_pow, hu.factorization, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hzu, add_zero] at hvx_j
        exact hvx_j
      subst b
      rw [heq_j, arithDeriv_mul, arithDeriv_prime_pow hx, arithDeriv_prime hu, mul_one] at hstep_j
      simp only [Nat.add_sub_cancel] at hstep_j
      have hfac_d : (a + 1) * x ^ a * u + x ^ (a + 1) = x ^ a * ((a + 1) * u + x) := by
        rw [pow_succ]; ring
      rw [hfac_d] at hstep_j
      have hy_eq : (a + 1) * u + x = y := Nat.eq_of_mul_eq_mul_left (pow_pos hx.pos a) hstep_j
      have := hu.pos
      omega
  -- Now `v_x(C.seq j) = 0`, so `¬ x ∣ C.seq j`. Split on form of `C.seq j`.
  have hx_ndvd_j : ¬ x ∣ C.seq j := by
    intro hd
    have := (hx.dvd_iff_one_le_factorization (C.ne_zero j)).mp hd
    omega
  rcases C.omega_le_two_cases hcard j with ⟨z, b, hz, hb2, hbz, heq_j⟩ |
    ⟨z, w, b, hz, hw, hzw, hb1, hbz, heq_j⟩
  · -- Type I `z ^ b`: `z ^ (b - 1) * b = x ^ a * y` with `z ≠ x`
    have hzx : z ≠ x := fun h ↦ hx_ndvd_j (by rw [heq_j, h]; exact dvd_pow_self x (by omega))
    rw [heq_j, arithDeriv_prime_pow hz] at hstep_j
    have hz_dvd : z ∣ x ^ a * y := by
      rw [← hstep_j]
      exact dvd_mul_of_dvd_right (dvd_pow_self z (by omega)) b
    have hzy : z = y := by
      rcases hz.dvd_mul.mp hz_dvd with h1 | h2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hz hx).mp (hz.dvd_of_dvd_pow h1)) hzx
      · exact (Nat.prime_dvd_prime_iff_eq hz hy).mp h2
    subst z
    have hb2_eq : b = 2 := by
      have hvy_s : (b * y ^ (b - 1)).factorization y = 1 := by
        rw [hstep_j, ← heq_i]; exact hfac_i_y
      rw [Nat.factorization_mul (by omega) (pow_ne_zero _ hy.ne_zero), Finsupp.add_apply,
        hy.factorization_pow, Finsupp.single_eq_same] at hvy_s
      omega
    subst b
    simp only [Nat.reduceSub, pow_one] at hstep_j
    have hxa2 : 2 = x ^ a := Nat.eq_of_mul_eq_mul_right hy.pos hstep_j
    have hx3 : 3 ≤ x := by have := hy.two_le; omega
    have hge9 : 9 ≤ x ^ a := le_trans (by norm_num : 9 ≤ 3 ^ 2)
      (le_trans (Nat.pow_le_pow_left hx3 2) (Nat.pow_le_pow_right (by omega) ha2))
    omega
  · -- Type II `z ^ b * w`
    by_cases hb2 : 2 ≤ b
    · -- Case (A): `b ≥ 2` forces `z = y`, `b = 2`, `2 * w + y = x ^ a`
      have hzx : z ≠ x := fun h ↦ hx_ndvd_j (by
        rw [heq_j, h]; exact dvd_mul_of_dvd_left (dvd_pow_self x (by omega)) w)
      rw [heq_j, arithDeriv_mul, arithDeriv_prime_pow hz, arithDeriv_prime hw, mul_one] at hstep_j
      have hfac_d : b * z ^ (b - 1) * w + z ^ b = z ^ (b - 1) * (b * w + z) := by
        have hp : z ^ b = z ^ (b - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        conv_lhs => rw [hp]
        ring
      rw [hfac_d] at hstep_j
      have hz_dvd : z ∣ x ^ a * y := by
        rw [← hstep_j]
        exact dvd_mul_of_dvd_left (dvd_pow_self z (by omega)) _
      have hzy : z = y := by
        rcases hz.dvd_mul.mp hz_dvd with h1 | h2
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hz hx).mp (hz.dvd_of_dvd_pow h1)) hzx
        · exact (Nat.prime_dvd_prime_iff_eq hz hy).mp h2
      subst z
      have hb_eq2 : b = 2 := by
        have hvy_s : (y ^ (b - 1) * (b * w + y)).factorization y = 1 := by
          rw [hstep_j, ← heq_i]; exact hfac_i_y
        rw [Nat.factorization_mul (pow_ne_zero _ hy.ne_zero) (by have := hw.pos; omega),
          Finsupp.add_apply, hy.factorization_pow, Finsupp.single_eq_same] at hvy_s
        omega
      subst b
      simp only [Nat.reduceSub, pow_one] at hstep_j
      have h2wy : 2 * w + y = x ^ a := by
        rw [mul_comm (x ^ a) y] at hstep_j
        exact Nat.eq_of_mul_eq_mul_left hy.pos hstep_j
      have hy3 : 3 ≤ y := by omega
      have hx5 : 5 ≤ x := by
        have : x ≠ 4 := by intro h; rw [h] at hx; norm_num at hx
        omega
      have ha4 : 4 ≤ a := by nlinarith only [hnat_ineq, hy3, hx5]
      have hx_pow : 125 * x ≤ x ^ a := by
        calc
          125 * x = 5 ^ 3 * x := by norm_num
          _ ≤ x ^ 3 * x := Nat.mul_le_mul_right x (Nat.pow_le_pow_left hx5 3)
          _ = x ^ 4 := by ring
          _ ≤ x ^ a := Nat.pow_le_pow_right (by omega) ha4
      have hw310 : 310 ≤ w := by omega
      have hLj : logAd (C.seq j) = (2 : ℚ) / (y : ℚ) + 1 / (w : ℚ) := by
        rw [heq_j, logAd_pow_mul_prime hy hw]; norm_num
      have hLj_ub : logAd (C.seq j) ≤ 2 / 3 + 1 / 310 := by
        rw [hLj]
        have h1 : (2 : ℚ) / (y : ℚ) ≤ 2 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hy3)
        have h2 : (1 : ℚ) / (w : ℚ) ≤ 1 / 310 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw310)
        linarith
      have hLi_ub' : logAd (C.seq i) < 4 / 3 := by
        have h1 : (1 : ℚ) / (y : ℚ) ≤ 1 / 3 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy3)
        linarith
      have hLj_pos : 0 < logAd (C.seq j) := logAd_pos (C.ge_two j)
      exact ⟨by linarith, by nlinarith only [hLj_ub, hLi_ub', hLj_pos]⟩
    · -- Case (B): `b = 1`, so `C.seq j = z * w` and `z + w = x ^ a * y ≥ 18`
      have hb_eq1 : b = 1 := by omega
      subst b
      simp only [pow_one] at heq_j
      rw [heq_j, arithDeriv_mul, arithDeriv_prime hz, arithDeriv_prime hw, one_mul, mul_one]
        at hstep_j
      have hx3 : 3 ≤ x := by have := hy.two_le; omega
      have hy2 : 2 ≤ y := hy.two_le
      have hzw18 : 18 ≤ z + w := by
        have h9 : 9 ≤ x ^ a := le_trans (by norm_num : 9 ≤ 3 ^ 2)
          (le_trans (Nat.pow_le_pow_left hx3 2) (Nat.pow_le_pow_right (by omega) ha2))
        have : 18 ≤ x ^ a * y := by nlinarith only [h9, hy2]
        omega
      have hLj : logAd (C.seq j) = (1 : ℚ) / (z : ℚ) + 1 / (w : ℚ) := by
        rw [heq_j, logAd_mul hz.ne_zero hw.ne_zero]
        unfold logAd
        rw [arithDeriv_prime hz, arithDeriv_prime hw]
        simp
      have hLj_ub : logAd (C.seq j) ≤ 9 / 16 := by
        rw [hLj]
        have hz2 := hz.two_le
        have hw2 := hw.two_le
        by_cases hz_eq2 : z = 2
        · subst hz_eq2
          have hw16 : 16 ≤ w := by omega
          have h1 : (1 : ℚ) / (w : ℚ) ≤ 1 / 16 :=
            one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw16)
          have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
          rw [h2]
          linarith
        · by_cases hw_eq2 : w = 2
          · subst hw_eq2
            have hz16 : 16 ≤ z := by omega
            have h1 : (1 : ℚ) / (z : ℚ) ≤ 1 / 16 :=
              one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz16)
            have h2 : ((2 : ℕ) : ℚ) = 2 := by norm_num
            rw [h2]
            linarith
          · have hz3 : 3 ≤ z := by omega
            have hw3 : 3 ≤ w := by omega
            have h9 : 9 ≤ z ∨ 9 ≤ w := by omega
            rcases h9 with h9z | h9w
            · have h1 : (1 : ℚ) / (z : ℚ) ≤ 1 / 9 :=
                one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h9z)
              have h2 : (1 : ℚ) / (w : ℚ) ≤ 1 / 3 :=
                one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hw3)
              linarith
            · have h1 : (1 : ℚ) / (z : ℚ) ≤ 1 / 3 :=
                one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz3)
              have h2 : (1 : ℚ) / (w : ℚ) ≤ 1 / 9 :=
                one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h9w)
              linarith
      have hLi_ub' : logAd (C.seq i) < 3 / 2 := by
        have h1 : (1 : ℚ) / (y : ℚ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hy2)
        linarith
      have hLj_pos : 0 < logAd (C.seq j) := logAd_pos (C.ge_two j)
      exact ⟨by linarith, by nlinarith only [hLj_ub, hLi_ub', hLj_pos]⟩

/-- **Theorem 7.2 (No `ω ≤ 2` Cycle):** Every reduced cycle contains an element with at least
`3` distinct prime factors. -/
theorem exists_omega_ge_three : ∃ i < C.k, 3 ≤ (C.seq i).primeFactors.card := by
  by_contra hno
  push Not at hno
  have hcard : ∀ i, (C.seq i).primeFactors.card ≤ 2 := by
    intro i
    rw [C.seq_mod i]
    have := hno (i % C.k) (Nat.mod_lt i (by have := C.hk; omega))
    omega
  let U := (Finset.range C.k).filter fun i ↦ 1 < logAd (C.seq i)
  let P := U.image C.pred
  let R := (Finset.range C.k) \ (U ∪ P)
  have hU_nonempty : U.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hle1 : ∀ i ∈ Finset.range C.k, logAd (C.seq i) ≤ 1 := by
      intro i hi
      by_contra hgt
      push Not at hgt
      have : i ∈ U := Finset.mem_filter.mpr ⟨hi, hgt⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    have hsum_le : ∑ i ∈ Finset.range C.k, logAd (C.seq i) ≤ (C.k : ℚ) := by
      calc
        ∑ i ∈ Finset.range C.k, logAd (C.seq i) ≤ ∑ _i ∈ Finset.range C.k, (1 : ℚ) :=
          Finset.sum_le_sum hle1
        _ = (C.k : ℚ) := by simp
    linarith [C.sum_logAd_gt_k]
  have hP_sub : P ⊆ Finset.range C.k := by
    intro j hj
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (C.pred_lt (Finset.mem_range.mp (Finset.mem_filter.mp hiU).1))
  have hUP_sub : U ∪ P ⊆ Finset.range C.k :=
    Finset.union_subset (Finset.filter_subset _ _) hP_sub
  have hdisj_UP : Disjoint U P := by
    rw [Finset.disjoint_left]
    intro j hjU hjP
    obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hjP
    have hi_lt : i < C.k := Finset.mem_range.mp (Finset.mem_filter.mp hiU).1
    have hi_gt : 1 < logAd (C.seq i) := (Finset.mem_filter.mp hiU).2
    have hpred_lt := (C.pred_of_logAd_gt_one hcard hi_lt hi_gt).1
    have hj_gt : 1 < logAd (C.seq (C.pred i)) := (Finset.mem_filter.mp hjU).2
    linarith
  have hpart : (U ∪ P) ∪ R = Finset.range C.k := Finset.union_sdiff_of_subset hUP_sub
  have hdisj_R : Disjoint (U ∪ P) R := Finset.disjoint_sdiff
  have hprod_P : ∏ j ∈ P, logAd (C.seq j) = ∏ i ∈ U, logAd (C.seq (C.pred i)) := by
    refine Finset.prod_image fun i hi j hj heq ↦ ?_
    exact C.pred_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) heq
  have hprod_UP : (∏ i ∈ U, logAd (C.seq i)) * (∏ j ∈ P, logAd (C.seq j)) < 1 := by
    rw [hprod_P, ← Finset.prod_mul_distrib]
    obtain ⟨i0, hi0U⟩ := hU_nonempty
    have hpair_pos : ∀ i ∈ U, 0 < logAd (C.seq i) * logAd (C.seq (C.pred i)) := fun i _ ↦
      mul_pos (logAd_pos (C.ge_two _)) (logAd_pos (C.ge_two _))
    have hpair_lt : ∀ i ∈ U, logAd (C.seq i) * logAd (C.seq (C.pred i)) < 1 := by
      intro i hi
      have h := (C.pred_of_logAd_gt_one hcard
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
        (Finset.mem_filter.mp hi).2).2
      linarith
    have hrest_le : ∏ i ∈ U.erase i0, (logAd (C.seq i) * logAd (C.seq (C.pred i))) ≤ 1 := by
      calc
        ∏ i ∈ U.erase i0, (logAd (C.seq i) * logAd (C.seq (C.pred i)))
          ≤ ∏ _i ∈ U.erase i0, (1 : ℚ) :=
            Finset.prod_le_prod (fun i hi ↦ le_of_lt (hpair_pos i (Finset.mem_of_mem_erase hi)))
              (fun i hi ↦ le_of_lt (hpair_lt i (Finset.mem_of_mem_erase hi)))
        _ = 1 := by simp
    have hrest_pos : 0 < ∏ i ∈ U.erase i0, (logAd (C.seq i) * logAd (C.seq (C.pred i))) :=
      Finset.prod_pos fun i hi ↦ hpair_pos i (Finset.mem_of_mem_erase hi)
    rw [← Finset.mul_prod_erase U _ hi0U]
    have h0 := hpair_lt i0 hi0U
    have h0p := hpair_pos i0 hi0U
    nlinarith only [h0, h0p, hrest_le, hrest_pos]
  have hprod_R_le : ∏ i ∈ R, logAd (C.seq i) ≤ 1 := by
    calc
      ∏ i ∈ R, logAd (C.seq i) ≤ ∏ _i ∈ R, (1 : ℚ) := by
        refine Finset.prod_le_prod (fun i _ ↦ le_of_lt (logAd_pos (C.ge_two i))) fun i hi ↦ ?_
        have hi_range : i ∈ Finset.range C.k := (Finset.mem_sdiff.mp hi).1
        have hi_notU : i ∉ U := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left P h)
        by_contra hgt
        push Not at hgt
        exact hi_notU (Finset.mem_filter.mpr ⟨hi_range, hgt⟩)
      _ = 1 := by simp
  have hprod_R_pos : 0 < ∏ i ∈ R, logAd (C.seq i) :=
    Finset.prod_pos fun i _ ↦ logAd_pos (C.ge_two i)
  have hprod_UP_pos : 0 < (∏ i ∈ U, logAd (C.seq i)) * (∏ j ∈ P, logAd (C.seq j)) :=
    mul_pos (Finset.prod_pos fun i _ ↦ logAd_pos (C.ge_two i))
      (Finset.prod_pos fun j _ ↦ logAd_pos (C.ge_two j))
  have htot : ∏ i ∈ Finset.range C.k, logAd (C.seq i) =
      ((∏ i ∈ U, logAd (C.seq i)) * (∏ j ∈ P, logAd (C.seq j))) *
        ∏ i ∈ R, logAd (C.seq i) := by
    rw [← hpart, Finset.prod_union hdisj_R, Finset.prod_union hdisj_UP]
  have hlt1 : ∏ i ∈ Finset.range C.k, logAd (C.seq i) < 1 := by
    rw [htot]
    nlinarith only [hprod_UP, hprod_UP_pos, hprod_R_le, hprod_R_pos]
  linarith [C.prod_logAd_eq_one]

/-- **Corollary 7.3:** Every reduced cycle uses at least `4` distinct primes. -/
theorem four_le_support_card : 4 ≤ C.support.card := by
  obtain ⟨i, hi, h3⟩ := C.exists_omega_ge_three
  have hlt := Finset.card_lt_card (C.primeFactors_ssubset_support i hi)
  omega

/-! ### Part 2: Sharp `|S| = 4` Creation Bounds -/

private theorem card_eq_four_ordered {s : Finset ℕ} (hs : s.card = 4) :
    ∃ p1 p2 p3 p4, p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ s = {p1, p2, p3, p4} := by
  have hs0 : s.Nonempty := Finset.card_pos.mp (by omega)
  let p1 := s.min' hs0
  have hp1_mem : p1 ∈ s := Finset.min'_mem s hs0
  let s1 := s.erase p1
  have hs1_card : s1.card = 3 := by rw [Finset.card_erase_of_mem hp1_mem, hs]
  have hs1_ne : s1.Nonempty := Finset.card_pos.mp (by omega)
  let p2 := s1.min' hs1_ne
  have hp2_mem1 : p2 ∈ s1 := Finset.min'_mem s1 hs1_ne
  have h12 : p1 < p2 := lt_of_le_of_ne (Finset.min'_le s p2 (Finset.mem_of_mem_erase hp2_mem1))
    (Finset.ne_of_mem_erase hp2_mem1).symm
  let s2 := s1.erase p2
  have hs2_card : s2.card = 2 := by rw [Finset.card_erase_of_mem hp2_mem1, hs1_card]
  have hs2_ne : s2.Nonempty := Finset.card_pos.mp (by omega)
  let p3 := s2.min' hs2_ne
  have hp3_mem2 : p3 ∈ s2 := Finset.min'_mem s2 hs2_ne
  have h23 : p2 < p3 := lt_of_le_of_ne (Finset.min'_le s1 p3 (Finset.mem_of_mem_erase hp3_mem2))
    (Finset.ne_of_mem_erase hp3_mem2).symm
  let s3 := s2.erase p3
  have hs3_card : s3.card = 1 := by rw [Finset.card_erase_of_mem hp3_mem2, hs2_card]
  obtain ⟨p4, hs3_eq⟩ := Finset.card_eq_one.mp hs3_card
  have hp4_mem3 : p4 ∈ s3 := by rw [hs3_eq]; simp
  have h34 : p3 < p4 := lt_of_le_of_ne (Finset.min'_le s2 p4 (Finset.mem_of_mem_erase hp4_mem3))
    (Finset.ne_of_mem_erase hp4_mem3).symm
  refine ⟨p1, p2, p3, p4, h12, h23, h34, ?_⟩
  have h2 : s2 = insert p3 s3 := (Finset.insert_erase hp3_mem2).symm
  have h1 : s1 = insert p2 s2 := (Finset.insert_erase hp2_mem1).symm
  have h0 : s = insert p1 s1 := (Finset.insert_erase hp1_mem).symm
  rw [h0, h1, h2, hs3_eq]

/-- When `|S| = 4` and `S = {p, a, b, d}` with `p ∉ (seq j).primeFactors`:
1. If `(seq j).primeFactors = {a, b, d}`, at least one exponent is `1`.
2. Sharp `(2')` upper bound on `Bfactor (seq j)` in terms of upper bounds `Ma, Mb, Md`.
3. Universal `ℕ` upper bound `Bfactor (seq j) < (2 * a + 1) * b * d` whenever `a ≤ b` and `a ≤ d`.
-/
private theorem Bfactor_bounds_of_four {j p a b d : ℕ} (hj : j < C.k)
    (hsupp : C.support = {p, a, b, d})
    (hpa : p ≠ a) (hpb : p ≠ b) (hpd : p ≠ d) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hv0 : (C.seq j).factorization p = 0) :
    ((C.seq j).primeFactors = {a, b, d} →
      (C.seq j).factorization a = 1 ∨ (C.seq j).factorization b = 1 ∨
        (C.seq j).factorization d = 1) ∧
    (∀ Ma Mb Md, C.maxVal a ≤ Ma → C.maxVal b ≤ Mb → C.maxVal d ≤ Md →
      Bfactor (C.seq j) ≤
        max (b * d + Mb * a * d + Md * a * b)
          (max (a * d + Ma * b * d + Md * a * b) (a * b + Ma * b * d + Mb * a * d))) ∧
    (a ≤ b → a ≤ d → Bfactor (C.seq j) < (2 * a + 1) * b * d) ∧
    Bfactor (C.seq j) < 3 * (a * b * d) := by
  have ha_p : a.Prime := C.prime_of_mem_support (by rw [hsupp]; simp)
  have hb_p : b.Prime := C.prime_of_mem_support (by rw [hsupp]; simp)
  have hd_p : d.Prime := C.prime_of_mem_support (by rw [hsupp]; simp)
  have hp_not_mem : p ∉ (C.seq j).primeFactors := fun h ↦ by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ h))
    omega
  have hsub : (C.seq j).primeFactors ⊆ {a, b, d} := by
    intro q hq
    have hqS := C.primeFactors_subset_support j hq
    rw [hsupp] at hqS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
    rcases hqS with rfl | hrest
    · exact absurd hq hp_not_mem
    · exact hrest
  -- (1) Full 3-support implies some exponent equals 1
  have hone : (C.seq j).primeFactors = {a, b, d} →
      (C.seq j).factorization a = 1 ∨ (C.seq j).factorization b = 1 ∨
        (C.seq j).factorization d = 1 := by
    intro hfull
    by_contra hnone
    push Not at hnone
    have ha_mem : a ∈ (C.seq j).primeFactors := by rw [hfull]; simp
    have hb_mem : b ∈ (C.seq j).primeFactors := by rw [hfull]; simp
    have hd_mem : d ∈ (C.seq j).primeFactors := by rw [hfull]; simp
    have ha_pos : 1 ≤ (C.seq j).factorization a :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ ha_mem))
    have hb_pos : 1 ≤ (C.seq j).factorization b :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hb_mem))
    have hd_pos : 1 ≤ (C.seq j).factorization d :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hd_mem))
    have ha_next : a ∈ (C.seq (j + 1)).primeFactors := by
      have hsucc := C.factorization_succ j ha_p (by omega)
      exact (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (j + 1))).2
        ⟨ha_p, (ha_p.dvd_iff_one_le_factorization (C.ne_zero _)).mpr (by omega)⟩
    have hb_next : b ∈ (C.seq (j + 1)).primeFactors := by
      have hsucc := C.factorization_succ j hb_p (by omega)
      exact (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (j + 1))).2
        ⟨hb_p, (hb_p.dvd_iff_one_le_factorization (C.ne_zero _)).mpr (by omega)⟩
    have hd_next : d ∈ (C.seq (j + 1)).primeFactors := by
      have hsucc := C.factorization_succ j hd_p (by omega)
      exact (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (j + 1))).2
        ⟨hd_p, (hd_p.dvd_iff_one_le_factorization (C.ne_zero _)).mpr (by omega)⟩
    obtain ⟨q, hq, hqdvd, hqndvd⟩ := exists_prime_dvd_arithDeriv_not_dvd (C.ge_two j)
      (C.not_prime j) fun _ hmem ↦ C.factorization_lt_prime j (Nat.prime_of_mem_primeFactors hmem)
    have hq_next : q ∈ (C.seq (j + 1)).primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero (C.ne_zero (j + 1))).2 ⟨hq, C.step j ▸ hqdvd⟩
    have hq_eq_p : q = p := by
      have hqS := C.primeFactors_subset_support (j + 1) hq_next
      rw [hsupp] at hqS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
      rcases hqS with hqp | hqa | hqb | hqd
      · exact hqp
      · exact absurd (hqa ▸ Nat.dvd_of_mem_primeFactors ha_mem) hqndvd
      · exact absurd (hqb ▸ Nat.dvd_of_mem_primeFactors hb_mem) hqndvd
      · exact absurd (hqd ▸ Nat.dvd_of_mem_primeFactors hd_mem) hqndvd
    subst q
    have hS_sub : C.support ⊆ (C.seq (j + 1)).primeFactors := by
      rw [hsupp]
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    have hmod : C.seq (j + 1) = C.seq ((j + 1) % C.k) := C.seq_mod (j + 1)
    have hss := C.primeFactors_ssubset_support ((j + 1) % C.k)
      (Nat.mod_lt _ (by have := C.hk; omega))
    rw [← hmod] at hss
    exact absurd (Finset.Subset.antisymm hss.subset hS_sub) hss.ne
  -- Helper: rad divides `a * b * d` and exact formula when `pf = {a, b, d}`
  have hrad_dvd_abd : rad (C.seq j) ∣ a * b * d := by
    unfold rad
    have hprod_abd : ∏ x ∈ ({a, b, d} : Finset ℕ), x = a * b * d := by
      rw [Finset.prod_insert (by simp [hab, had]), Finset.prod_pair hbd]; ring
    rw [← hprod_abd]
    exact Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hrad_le_abd : rad (C.seq j) ≤ a * b * d :=
    Nat.le_of_dvd (mul_pos (mul_pos ha_p.pos hb_p.pos) hd_p.pos) hrad_dvd_abd
  -- Coarse bound `Bfactor < 3 * (a * b * d)`
  have hcoarse : Bfactor (C.seq j) < 3 * (a * b * d) := by
    unfold Bfactor
    have hterm : ∀ q ∈ (C.seq j).primeFactors,
        (C.seq j).factorization q * (rad (C.seq j) / q) < a * b * d := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hvlt := C.factorization_lt_prime j hqp
      have hq_dvd : q ∣ rad (C.seq j) := Finset.dvd_prod_of_mem _ hq
      have hmul : q * (rad (C.seq j) / q) = rad (C.seq j) := Nat.mul_div_cancel' hq_dvd
      have hpos_div : 0 < rad (C.seq j) / q :=
        Nat.div_pos (Nat.le_of_dvd (rad_pos _) hq_dvd) hqp.pos
      have hlt_rad : (C.seq j).factorization q * (rad (C.seq j) / q) < rad (C.seq j) := by
        conv_rhs => rw [← hmul]
        exact Nat.mul_lt_mul_of_pos_right hvlt hpos_div
      exact lt_of_lt_of_le hlt_rad hrad_le_abd
    have hne : (C.seq j).primeFactors.Nonempty :=
      Nat.nonempty_primeFactors.mpr (C.ge_two j)
    have hsum_lt : ∑ q ∈ (C.seq j).primeFactors, (C.seq j).factorization q * (rad (C.seq j) / q) <
        ∑ _q ∈ (C.seq j).primeFactors, (a * b * d) :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    simp only [Finset.sum_const, smul_eq_mul] at hsum_lt
    have hcard_le : (C.seq j).primeFactors.card ≤ 3 := by
      have h3 : ({a, b, d} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
      exact h3 ▸ Finset.card_le_card hsub
    have : (C.seq j).primeFactors.card * (a * b * d) ≤ 3 * (a * b * d) :=
      Nat.mul_le_mul_right _ hcard_le
    omega
  -- Exact formula when `pf = {a, b, d}`
  have hfull_B : (C.seq j).primeFactors = {a, b, d} →
      Bfactor (C.seq j) =
        (C.seq j).factorization a * (b * d) +
        (C.seq j).factorization b * (a * d) +
        (C.seq j).factorization d * (a * b) := by
    intro hfull
    have hrad_eq : rad (C.seq j) = a * b * d := by
      unfold rad
      rw [hfull, Finset.prod_insert (by simp [hab, had]), Finset.prod_pair hbd]
      ring
    unfold Bfactor
    rw [hfull, hrad_eq, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]
    have hda : a * b * d / a = b * d := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ ha_p.pos]
    have hdb : a * b * d / b = a * d := by
      have : a * b * d = b * (a * d) := by ring
      rw [this, Nat.mul_div_cancel_left _ hb_p.pos]
    have hdd : a * b * d / d = a * b := Nat.mul_div_cancel _ hd_p.pos
    rw [hda, hdb, hdd]
    ring
  -- (2) Sharp `(2')` bound
  have hsharp : ∀ Ma Mb Md, C.maxVal a ≤ Ma → C.maxVal b ≤ Mb → C.maxVal d ≤ Md →
      Bfactor (C.seq j) ≤
        max (b * d + Mb * a * d + Md * a * b)
          (max (a * d + Ma * b * d + Md * a * b) (a * b + Ma * b * d + Mb * a * d)) := by
    intro Ma Mb Md hMa hMb hMd
    have hva : (C.seq j).factorization a ≤ Ma := le_trans (C.le_maxVal hj a) hMa
    have hvb : (C.seq j).factorization b ≤ Mb := le_trans (C.le_maxVal hj b) hMb
    have hvd : (C.seq j).factorization d ≤ Md := le_trans (C.le_maxVal hj d) hMd
    by_cases hfull : (C.seq j).primeFactors = {a, b, d}
    · rw [hfull_B hfull]
      rcases hone hfull with h1 | h1 | h1
      · refine le_trans ?_ (le_max_left _ _)
        rw [h1, one_mul]
        have t1 : (C.seq j).factorization b * (a * d) ≤ Mb * a * d := by
          rw [mul_assoc Mb]; exact Nat.mul_le_mul_right _ hvb
        have t2 : (C.seq j).factorization d * (a * b) ≤ Md * a * b := by
          rw [mul_assoc Md]; exact Nat.mul_le_mul_right _ hvd
        omega
      · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
        rw [h1, one_mul]
        have t1 : (C.seq j).factorization a * (b * d) ≤ Ma * b * d := by
          rw [mul_assoc Ma]; exact Nat.mul_le_mul_right _ hva
        have t2 : (C.seq j).factorization d * (a * b) ≤ Md * a * b := by
          rw [mul_assoc Md]; exact Nat.mul_le_mul_right _ hvd
        omega
      · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
        rw [h1, one_mul]
        have t1 : (C.seq j).factorization a * (b * d) ≤ Ma * b * d := by
          rw [mul_assoc Ma]; exact Nat.mul_le_mul_right _ hva
        have t2 : (C.seq j).factorization b * (a * d) ≤ Mb * a * d := by
          rw [mul_assoc Mb]; exact Nat.mul_le_mul_right _ hvb
        omega
    · have hB_le_sum : Bfactor (C.seq j) ≤
          (C.seq j).factorization a * (b * d) +
          (C.seq j).factorization b * (a * d) +
          (C.seq j).factorization d * (a * b) := by
        unfold Bfactor
        have hterm_le : ∀ q ∈ (C.seq j).primeFactors,
            (C.seq j).factorization q * (rad (C.seq j) / q) ≤
              (C.seq j).factorization q * (a * b * d / q) := by
          intro q _
          exact Nat.mul_le_mul_left _ (Nat.div_le_div_right hrad_le_abd)
        have h1 : ∑ q ∈ (C.seq j).primeFactors, (C.seq j).factorization q * (rad (C.seq j) / q) ≤
            ∑ q ∈ ({a, b, d} : Finset ℕ), (C.seq j).factorization q * (a * b * d / q) :=
          le_trans (Finset.sum_le_sum hterm_le) (Finset.sum_le_sum_of_subset hsub)
        rw [Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at h1
        have hda : a * b * d / a = b * d := by
          rw [mul_assoc, Nat.mul_div_cancel_left _ ha_p.pos]
        have hdb : a * b * d / b = a * d := by
          have : a * b * d = b * (a * d) := by ring
          rw [this, Nat.mul_div_cancel_left _ hb_p.pos]
        have hdd : a * b * d / d = a * b := Nat.mul_div_cancel _ hd_p.pos
        rw [hda, hdb, hdd] at h1
        linarith
      have hmiss : a ∉ (C.seq j).primeFactors ∨ b ∉ (C.seq j).primeFactors ∨
          d ∉ (C.seq j).primeFactors := by
        by_contra hall
        push Not at hall
        apply hfull
        refine Finset.Subset.antisymm hsub fun r hr ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
      rcases hmiss with hm | hm | hm
      · have h0 : (C.seq j).factorization a = 0 :=
          Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hm)
        refine le_trans hB_le_sum (le_trans ?_ (le_max_left _ _))
        rw [h0, zero_mul, zero_add]
        have t1 : (C.seq j).factorization b * (a * d) ≤ Mb * a * d := by
          rw [mul_assoc Mb]; exact Nat.mul_le_mul_right _ hvb
        have t2 : (C.seq j).factorization d * (a * b) ≤ Md * a * b := by
          rw [mul_assoc Md]; exact Nat.mul_le_mul_right _ hvd
        omega
      · have h0 : (C.seq j).factorization b = 0 :=
          Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hm)
        refine le_trans hB_le_sum (le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [h0, zero_mul, add_zero]
        have t1 : (C.seq j).factorization a * (b * d) ≤ Ma * b * d := by
          rw [mul_assoc Ma]; exact Nat.mul_le_mul_right _ hva
        have t2 : (C.seq j).factorization d * (a * b) ≤ Md * a * b := by
          rw [mul_assoc Md]; exact Nat.mul_le_mul_right _ hvd
        omega
      · have h0 : (C.seq j).factorization d = 0 :=
          Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hm)
        refine le_trans hB_le_sum (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _)))
        rw [h0, zero_mul, add_zero]
        have t1 : (C.seq j).factorization a * (b * d) ≤ Ma * b * d := by
          rw [mul_assoc Ma]; exact Nat.mul_le_mul_right _ hva
        have t2 : (C.seq j).factorization b * (a * d) ≤ Mb * a * d := by
          rw [mul_assoc Mb]; exact Nat.mul_le_mul_right _ hvb
        omega
  -- (3) Universal `(2 * a + 1) * b * d` bound when `a ≤ b` and `a ≤ d`
  have h2a1 : a ≤ b → a ≤ d → Bfactor (C.seq j) < (2 * a + 1) * b * d := by
    intro hle_ab hle_ad
    have hma : C.maxVal a ≤ a - 1 := by have := C.maxVal_lt_prime ha_p; omega
    have hmb : C.maxVal b ≤ b - 1 := by have := C.maxVal_lt_prime hb_p; omega
    have hmd : C.maxVal d ≤ d - 1 := by have := C.maxVal_lt_prime hd_p; omega
    have hsh := hsharp (a - 1) (b - 1) (d - 1) hma hmb hmd
    have ha1 : 1 ≤ a := ha_p.one_le
    have hb1 : 1 ≤ b := hb_p.one_le
    have hd1 : 1 ≤ d := hd_p.one_le
    have h1 : b * d + (b - 1) * a * d + (d - 1) * a * b < (2 * a + 1) * b * d := by
      zify [ha1, hb1, hd1]; nlinarith only [ha1, hb1, hd1]
    have h2 : a * d + (a - 1) * b * d + (d - 1) * a * b < (2 * a + 1) * b * d := by
      zify [ha1, hb1, hd1]; nlinarith only [hle_ab, ha1, hb1, hd1]
    have h3 : a * b + (a - 1) * b * d + (b - 1) * a * d < (2 * a + 1) * b * d := by
      zify [ha1, hb1, hd1]; nlinarith only [hle_ad, ha1, hb1, hd1]
    omega
  exact ⟨hone, hsharp, h2a1, hcoarse⟩

/-! ### Part 3: Theorem 7.7 (No 4-Prime Cycle, hence `|S| ≥ 5`) -/

private theorem le_of_pow_lt_pow {p c k : ℕ} (hp : 2 ≤ p) (h : p ^ c < p ^ k) : c ≤ k - 1 := by
  have hlt : c < k := (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp h
  omega

private theorem le_of_pow_lt_const {p c k B q : ℕ} (h1 : p ^ c < B)
    (hqp : q ≤ p) (hB : B ≤ q ^ k) (hq : 2 ≤ q) : c ≤ k - 1 :=
  le_of_pow_lt_pow (by omega) (lt_of_lt_of_le h1 (le_trans hB (Nat.pow_le_pow_left hqp k)))

private theorem frac_le_of_le {c a p q : ℕ} (hca : c ≤ a) (hqp : q ≤ p) (hq : 0 < q) :
    (c : ℚ) / (p : ℚ) ≤ (a : ℚ) / (q : ℚ) := by
  have hqQ : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hpQ : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hpQ hqQ]
  have h1 : (c : ℚ) ≤ (a : ℚ) := by exact_mod_cast hca
  have h2 : (q : ℚ) ≤ (p : ℚ) := by exact_mod_cast hqp
  nlinarith only [h1, h2, hqQ, hpQ]

/-- Bundled data of a hypothetical 4-prime reduced cycle, to keep each case analysis fast. -/
private structure FourPrime (C : ReducedCycle) where
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  p4 : ℕ
  h12 : p1 < p2
  h23 : p2 < p3
  h34 : p3 < p4
  hp1 : p1.Prime
  hp2 : p2.Prime
  hp3 : p3.Prime
  hp4 : p4.Prime
  hsupp : C.support = {p1, p2, p3, p4}

namespace FourPrime

variable {C : ReducedCycle} (D : FourPrime C)

noncomputable def c1 : ℕ := C.maxVal D.p1
noncomputable def c2 : ℕ := C.maxVal D.p2
noncomputable def c3 : ℕ := C.maxVal D.p3
noncomputable def c4 : ℕ := C.maxVal D.p4

private theorem c1_pos : 1 ≤ D.c1 := C.one_le_maxVal (by rw [D.hsupp]; simp)
private theorem c2_pos : 1 ≤ D.c2 := C.one_le_maxVal (by rw [D.hsupp]; simp)
private theorem c3_pos : 1 ≤ D.c3 := C.one_le_maxVal (by rw [D.hsupp]; simp)
private theorem c4_pos : 1 ≤ D.c4 := C.one_le_maxVal (by rw [D.hsupp]; simp)

private theorem c1_le : D.c1 ≤ D.p1 - 1 := by have := C.maxVal_lt_prime D.hp1; unfold c1; omega
private theorem c2_le : D.c2 ≤ D.p2 - 1 := by have := C.maxVal_lt_prime D.hp2; unfold c2; omega
private theorem c3_le : D.c3 ≤ D.p3 - 1 := by have := C.maxVal_lt_prime D.hp3; unfold c3; omega
private theorem c4_le : D.c4 ≤ D.p4 - 1 := by have := C.maxVal_lt_prime D.hp4; unfold c4; omega

private theorem ineq1 :
    (2 : ℚ) < (D.c1 : ℚ) / D.p1 + (D.c2 : ℚ) / D.p2 +
      (D.c3 : ℚ) / D.p3 + (D.c4 : ℚ) / D.p4 := by
  have h2 := C.two_lt_sum_maxVal_div_prime
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  rw [D.hsupp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_pair (by omega)] at h2
  unfold c1 c2 c3 c4
  linarith

private theorem ineq3 :
    (1 : ℚ) / D.p1 + (1 : ℚ) / D.p2 < (D.c3 : ℚ) / D.p3 + (D.c4 : ℚ) / D.p4 := by
  have h1 : (D.c1 : ℚ) / D.p1 ≤ 1 - (1 : ℚ) / D.p1 := by
    have hpQ : (0 : ℚ) < (D.p1 : ℚ) := Nat.cast_pos.mpr D.hp1.pos
    have hnat : D.c1 + 1 ≤ D.p1 := by have := D.c1_le; have := D.hp1.two_le; omega
    have hQ : (D.c1 : ℚ) + 1 ≤ (D.p1 : ℚ) := by exact_mod_cast hnat
    rw [le_sub_iff_add_le, ← add_div, div_le_one hpQ]; linarith
  have h2 : (D.c2 : ℚ) / D.p2 ≤ 1 - (1 : ℚ) / D.p2 := by
    have hpQ : (0 : ℚ) < (D.p2 : ℚ) := Nat.cast_pos.mpr D.hp2.pos
    have hnat : D.c2 + 1 ≤ D.p2 := by have := D.c2_le; have := D.hp2.two_le; omega
    have hQ : (D.c2 : ℚ) + 1 ≤ (D.p2 : ℚ) := by exact_mod_cast hnat
    rw [le_sub_iff_add_le, ← add_div, div_le_one hpQ]; linarith
  linarith [D.ineq1]

private theorem sum_ub (a1 a2 a3 a4 q1 q2 q3 q4 : ℕ)
    (h1 : D.c1 ≤ a1) (h2 : D.c2 ≤ a2) (h3 : D.c3 ≤ a3) (h4 : D.c4 ≤ a4)
    (r1 : q1 ≤ D.p1) (r2 : q2 ≤ D.p2) (r3 : q3 ≤ D.p3) (r4 : q4 ≤ D.p4)
    (z1 : 0 < q1) (z2 : 0 < q2) (z3 : 0 < q3) (z4 : 0 < q4) :
    (2 : ℚ) < (a1 : ℚ) / q1 + (a2 : ℚ) / q2 + (a3 : ℚ) / q3 + (a4 : ℚ) / q4 := by
  linarith [D.ineq1, frac_le_of_le h1 r1 z1, frac_le_of_le h2 r2 z2,
    frac_le_of_le h3 r3 z3, frac_le_of_le h4 r4 z4]

private theorem ineq3_ub (a3 a4 q3 q4 : ℕ)
    (h3 : D.c3 ≤ a3) (h4 : D.c4 ≤ a4)
    (r3 : q3 ≤ D.p3) (r4 : q4 ≤ D.p4) (z3 : 0 < q3) (z4 : 0 < q4) :
    (1 : ℚ) / D.p1 + (1 : ℚ) / D.p2 < (a3 : ℚ) / q3 + (a4 : ℚ) / q4 := by
  linarith [D.ineq3, frac_le_of_le h3 r3 z3, frac_le_of_le h4 r4 z4]

private theorem cr4_sharp : D.p4 ^ D.c4 < (2 * D.p1 + 1) * D.p2 * D.p3 := by
  obtain ⟨j, hj, hv0, hdvd⟩ := C.exists_creation_step (by rw [D.hsupp]; simp : D.p4 ∈ C.support)
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hsupp' : C.support = {D.p4, D.p1, D.p2, D.p3} := by
    rw [D.hsupp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB := C.Bfactor_bounds_of_four hj hsupp' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hv0
  have hle := Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j; omega) hdvd
  exact lt_of_le_of_lt hle (hB.2.2.1 (by omega) (by omega))

private theorem cr3_sharp : D.p3 ^ D.c3 < (2 * D.p1 + 1) * D.p2 * D.p4 := by
  obtain ⟨j, hj, hv0, hdvd⟩ := C.exists_creation_step (by rw [D.hsupp]; simp : D.p3 ∈ C.support)
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hsupp' : C.support = {D.p3, D.p1, D.p2, D.p4} := by
    rw [D.hsupp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB := C.Bfactor_bounds_of_four hj hsupp' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hv0
  have hle := Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j; omega) hdvd
  exact lt_of_le_of_lt hle (hB.2.2.1 (by omega) (by omega))

private theorem cr2_sharp : D.p2 ^ D.c2 < (2 * D.p1 + 1) * D.p3 * D.p4 := by
  obtain ⟨j, hj, hv0, hdvd⟩ := C.exists_creation_step (by rw [D.hsupp]; simp : D.p2 ∈ C.support)
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hsupp' : C.support = {D.p2, D.p1, D.p3, D.p4} := by
    rw [D.hsupp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB := C.Bfactor_bounds_of_four hj hsupp' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hv0
  have hle := Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j; omega) hdvd
  exact lt_of_le_of_lt hle (hB.2.2.1 (by omega) (by omega))

private theorem cr4_coarse : D.p4 ^ D.c4 < 3 * (D.p1 * D.p2 * D.p3) := by
  have h1 := D.cr4_sharp
  have h2 := D.hp1.two_le; have h3 := D.hp2.pos; have h4 := D.hp3.pos
  have : (2 * D.p1 + 1) * D.p2 * D.p3 < 3 * (D.p1 * D.p2 * D.p3) := by
    have ha : 2 * D.p1 + 1 < 3 * D.p1 := by omega
    have hb : (2 * D.p1 + 1) * (D.p2 * D.p3) < (3 * D.p1) * (D.p2 * D.p3) :=
      Nat.mul_lt_mul_of_pos_right ha (mul_pos h3 h4)
    have hc : (2 * D.p1 + 1) * D.p2 * D.p3 = (2 * D.p1 + 1) * (D.p2 * D.p3) := by ring
    have hd : 3 * (D.p1 * D.p2 * D.p3) = (3 * D.p1) * (D.p2 * D.p3) := by ring
    omega
  omega

private theorem cr3_coarse : D.p3 ^ D.c3 < 3 * (D.p1 * D.p2 * D.p4) := by
  have h1 := D.cr3_sharp
  have h2 := D.hp1.two_le; have h3 := D.hp2.pos; have h4 := D.hp4.pos
  have : (2 * D.p1 + 1) * D.p2 * D.p4 < 3 * (D.p1 * D.p2 * D.p4) := by
    have ha : 2 * D.p1 + 1 < 3 * D.p1 := by omega
    have hb : (2 * D.p1 + 1) * (D.p2 * D.p4) < (3 * D.p1) * (D.p2 * D.p4) :=
      Nat.mul_lt_mul_of_pos_right ha (mul_pos h3 h4)
    have hc : (2 * D.p1 + 1) * D.p2 * D.p4 = (2 * D.p1 + 1) * (D.p2 * D.p4) := by ring
    have hd : 3 * (D.p1 * D.p2 * D.p4) = (3 * D.p1) * (D.p2 * D.p4) := by ring
    omega
  omega

private theorem cr2_coarse : D.p2 ^ D.c2 < 3 * (D.p1 * D.p3 * D.p4) := by
  have h1 := D.cr2_sharp
  have h2 := D.hp1.two_le; have h3 := D.hp3.pos; have h4 := D.hp4.pos
  have : (2 * D.p1 + 1) * D.p3 * D.p4 < 3 * (D.p1 * D.p3 * D.p4) := by
    have ha : 2 * D.p1 + 1 < 3 * D.p1 := by omega
    have hb : (2 * D.p1 + 1) * (D.p3 * D.p4) < (3 * D.p1) * (D.p3 * D.p4) :=
      Nat.mul_lt_mul_of_pos_right ha (mul_pos h3 h4)
    have hc : (2 * D.p1 + 1) * D.p3 * D.p4 = (2 * D.p1 + 1) * (D.p3 * D.p4) := by ring
    have hd : 3 * (D.p1 * D.p3 * D.p4) = (3 * D.p1) * (D.p3 * D.p4) := by ring
    omega
  omega

private theorem p4_le_pow : D.p4 ≤ D.p4 ^ D.c4 :=
  Nat.le_self_pow (by have := D.c4_pos; omega) D.p4

private theorem p4_lt_sharp : D.p4 < (2 * D.p1 + 1) * D.p2 * D.p3 :=
  lt_of_le_of_lt D.p4_le_pow D.cr4_sharp

private theorem p4_lt_3 : D.p4 < 3 * (D.p1 * D.p2 * D.p3) :=
  lt_of_le_of_lt D.p4_le_pow D.cr4_coarse

private theorem cr4_2' {M1 M2 M3 : ℕ} (h1 : D.c1 ≤ M1) (h2 : D.c2 ≤ M2) (h3 : D.c3 ≤ M3) :
    D.p4 ^ D.c4 ≤
      max (D.p2 * D.p3 + M2 * D.p1 * D.p3 + M3 * D.p1 * D.p2)
        (max (D.p1 * D.p3 + M1 * D.p2 * D.p3 + M3 * D.p1 * D.p2)
          (D.p1 * D.p2 + M1 * D.p2 * D.p3 + M2 * D.p1 * D.p3)) := by
  obtain ⟨j, hj, hv0, hdvd⟩ := C.exists_creation_step (by rw [D.hsupp]; simp : D.p4 ∈ C.support)
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hsupp' : C.support = {D.p4, D.p1, D.p2, D.p3} := by
    rw [D.hsupp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB := C.Bfactor_bounds_of_four hj hsupp' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hv0
  have hle := Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j; omega) hdvd
  exact le_trans hle (hB.2.1 M1 M2 M3 h1 h2 h3)

private theorem cr3_2' {M1 M2 M4 : ℕ} (h1 : D.c1 ≤ M1) (h2 : D.c2 ≤ M2) (h4 : D.c4 ≤ M4) :
    D.p3 ^ D.c3 ≤
      max (D.p2 * D.p4 + M2 * D.p1 * D.p4 + M4 * D.p1 * D.p2)
        (max (D.p1 * D.p4 + M1 * D.p2 * D.p4 + M4 * D.p1 * D.p2)
          (D.p1 * D.p2 + M1 * D.p2 * D.p4 + M2 * D.p1 * D.p4)) := by
  obtain ⟨j, hj, hv0, hdvd⟩ := C.exists_creation_step (by rw [D.hsupp]; simp : D.p3 ∈ C.support)
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hsupp' : C.support = {D.p3, D.p1, D.p2, D.p4} := by
    rw [D.hsupp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB := C.Bfactor_bounds_of_four hj hsupp' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hv0
  have hle := Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j; omega) hdvd
  exact le_trans hle (hB.2.1 M1 M2 M4 h1 h2 h4)

private theorem cr2_2' {M1 M3 M4 : ℕ} (h1 : D.c1 ≤ M1) (h3 : D.c3 ≤ M3) (h4 : D.c4 ≤ M4) :
    D.p2 ^ D.c2 ≤
      max (D.p3 * D.p4 + M3 * D.p1 * D.p4 + M4 * D.p1 * D.p3)
        (max (D.p1 * D.p4 + M1 * D.p3 * D.p4 + M4 * D.p1 * D.p3)
          (D.p1 * D.p3 + M1 * D.p3 * D.p4 + M3 * D.p1 * D.p4)) := by
  obtain ⟨j, hj, hv0, hdvd⟩ := C.exists_creation_step (by rw [D.hsupp]; simp : D.p2 ∈ C.support)
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hsupp' : C.support = {D.p2, D.p1, D.p3, D.p4} := by
    rw [D.hsupp]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hB := C.Bfactor_bounds_of_four hj hsupp' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hv0
  have hle := Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j; omega) hdvd
  exact le_trans hle (hB.2.1 M1 M3 M4 h1 h3 h4)

private theorem p4_ge7 : 7 ≤ D.p4 := by
  have h1 := D.hp1.two_le; have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have h4 : D.p3 ≠ 4 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
  have h6 : D.p4 ≠ 6 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
  omega

private theorem c4_le3 : D.c4 ≤ 3 := by
  have hcr := D.cr4_coarse
  have h7 := D.p4_ge7
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hprod : D.p1 * D.p2 * D.p3 < D.p4 ^ 3 := by
    have h1 : D.p1 * D.p2 < D.p4 * D.p4 := Nat.mul_lt_mul'' (by omega) (by omega)
    have h2 : (D.p1 * D.p2) * D.p3 < (D.p4 * D.p4) * D.p4 := Nat.mul_lt_mul'' h1 h34
    simpa [pow_three, mul_assoc] using h2
  have hlt4 : D.p4 ^ D.c4 < D.p4 ^ 4 := by
    have h3 : 3 * (D.p1 * D.p2 * D.p3) < D.p4 * D.p4 ^ 3 :=
      Nat.mul_lt_mul'' (by omega) hprod
    have : D.p4 * D.p4 ^ 3 = D.p4 ^ 4 := by ring
    omega
  exact le_of_pow_lt_pow D.hp4.two_le hlt4

private theorem p3_lt_of_ineq3_le {num den : ℕ} (hden : 0 < den)
    (hlhs : (num : ℚ) / den ≤ (1 : ℚ) / D.p1 + (1 : ℚ) / D.p2) (hc3 : D.c3 ≤ 5) :
    num * D.p3 < 8 * den := by
  have hlt := D.ineq3_ub 5 3 D.p3 D.p3 hc3 D.c4_le3 le_rfl (le_of_lt D.h34) D.hp3.pos D.hp3.pos
  rw [← add_div] at hlt
  have h1 : (num : ℚ) / den < (8 : ℚ) / D.p3 := by norm_num at hlt hlhs; linarith
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hden) (Nat.cast_pos.mpr D.hp3.pos)] at h1
  exact_mod_cast h1

private theorem big_p3 (hp3_11 : 11 ≤ D.p3) : D.c3 ≤ 5 ∧ D.p3 < 4 * D.p2 := by
  have hc3_le5 : D.c3 ≤ 5 := by
    have hcr3 := D.cr3_coarse
    have hp4 := D.p4_lt_3
    have h1 : D.p3 ^ D.c3 < 9 * (D.p1 * D.p2) ^ 2 * D.p3 := by
      have hm := Nat.mul_lt_mul_of_pos_left hp4
        (Nat.mul_pos (by omega) (Nat.mul_pos D.hp1.pos D.hp2.pos) : 0 < 3 * (D.p1 * D.p2))
      have : 3 * (D.p1 * D.p2) * (3 * (D.p1 * D.p2 * D.p3)) = 9 * (D.p1 * D.p2) ^ 2 * D.p3 := by
        ring
      have : 3 * (D.p1 * D.p2 * D.p4) = 3 * (D.p1 * D.p2) * D.p4 := by ring
      omega
    have h12 := D.h12; have h23 := D.h23
    have hprod : D.p1 * D.p2 < D.p3 ^ 2 := by
      simpa [sq] using Nat.mul_lt_mul'' (by omega : D.p1 < D.p3) h23
    have hsq : (D.p1 * D.p2) ^ 2 < D.p3 ^ 4 := by
      have := Nat.pow_lt_pow_left hprod (by omega : 2 ≠ 0)
      simpa [← pow_mul] using this
    have h2 : 9 * (D.p1 * D.p2) ^ 2 * D.p3 < D.p3 ^ 6 := by
      have ha : 9 * (D.p1 * D.p2) ^ 2 < 9 * D.p3 ^ 4 := Nat.mul_lt_mul_of_pos_left hsq (by omega)
      have hb : 9 * (D.p1 * D.p2) ^ 2 * D.p3 < 9 * D.p3 ^ 4 * D.p3 :=
        Nat.mul_lt_mul_of_pos_right ha D.hp3.pos
      have hc : 9 * D.p3 ^ 5 < D.p3 * D.p3 ^ 5 :=
        Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos D.hp3.pos 5)
      have hd : 9 * D.p3 ^ 4 * D.p3 = 9 * D.p3 ^ 5 := by ring
      have he : D.p3 * D.p3 ^ 5 = D.p3 ^ 6 := by ring
      omega
    exact le_of_pow_lt_pow D.hp3.two_le (lt_trans h1 h2)
  have hp3_lt : D.p3 < 4 * D.p2 := by
    have hlt := D.ineq3_ub 5 3 D.p3 D.p3 hc3_le5 D.c4_le3 le_rfl (le_of_lt D.h34)
      D.hp3.pos D.hp3.pos
    rw [← add_div] at hlt
    have h1 : (1 : ℚ) / D.p2 < (1 : ℚ) / D.p1 :=
      one_div_lt_one_div_of_lt (Nat.cast_pos.mpr D.hp1.pos) (by exact_mod_cast D.h12)
    have h2 : (2 : ℚ) / D.p2 < (8 : ℚ) / D.p3 := by
      have : ((5 : ℕ) : ℚ) + ((3 : ℕ) : ℚ) = 8 := by norm_num
      rw [this] at hlt
      have h2p : (1 : ℚ) / D.p2 + (1 : ℚ) / D.p2 = (2 : ℚ) / D.p2 := by ring
      linarith
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr D.hp2.pos) (Nat.cast_pos.mpr D.hp3.pos)] at h2
    have hnat : 2 * D.p3 < 8 * D.p2 := by exact_mod_cast h2
    omega
  exact ⟨hc3_le5, hp3_lt⟩

/-- Step 2 of Theorem 7.7: `p2 ≤ 11`. -/
private theorem p2_le11 : D.p2 ≤ 11 := by
  by_contra hgt11
  have hp2_13 : 13 ≤ D.p2 := by
    have : D.p2 ≠ 12 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
    omega
  have hp3_17 : 17 ≤ D.p3 := by
    have h23 := D.h23
    have h14 : D.p3 ≠ 14 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    have h15 : D.p3 ≠ 15 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    have h16 : D.p3 ≠ 16 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    omega
  have hp4_19 : 19 ≤ D.p4 := by
    have h34 := D.h34
    have h18 : D.p4 ≠ 18 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
    omega
  obtain ⟨hc3_le5, hp3_lt⟩ := D.big_p3 (by omega)
  have hc2_le6 : D.c2 ≤ 6 := by
    have hcr2 := D.cr2_coarse
    have hp4 := D.p4_lt_3
    have h1 : D.p2 ^ D.c2 < 9 * D.p1 ^ 2 * D.p2 * D.p3 ^ 2 := by
      have hm := Nat.mul_lt_mul_of_pos_left hp4
        (Nat.mul_pos (by omega) (Nat.mul_pos D.hp1.pos D.hp3.pos) : 0 < 3 * (D.p1 * D.p3))
      have : 3 * (D.p1 * D.p3) * (3 * (D.p1 * D.p2 * D.p3)) = 9 * D.p1 ^ 2 * D.p2 * D.p3 ^ 2 := by
        ring
      have : 3 * (D.p1 * D.p3 * D.p4) = 3 * (D.p1 * D.p3) * D.p4 := by ring
      omega
    have hsq1 : D.p1 ^ 2 < D.p2 ^ 2 := Nat.pow_lt_pow_left D.h12 (by omega)
    have hsq3 : D.p3 ^ 2 < 16 * D.p2 ^ 2 := by
      have := Nat.pow_lt_pow_left hp3_lt (by omega : 2 ≠ 0)
      have : (4 * D.p2) ^ 2 = 16 * D.p2 ^ 2 := by ring
      omega
    have h2 : 9 * D.p1 ^ 2 * D.p2 * D.p3 ^ 2 < 144 * D.p2 ^ 5 := by
      have ha : D.p1 ^ 2 * D.p3 ^ 2 < D.p2 ^ 2 * (16 * D.p2 ^ 2) := Nat.mul_lt_mul'' hsq1 hsq3
      have hb := Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos (by omega) D.hp2.pos : 0 < 9 * D.p2)
      have hc : 9 * D.p2 * (D.p1 ^ 2 * D.p3 ^ 2) = 9 * D.p1 ^ 2 * D.p2 * D.p3 ^ 2 := by ring
      have hd : 9 * D.p2 * (D.p2 ^ 2 * (16 * D.p2 ^ 2)) = 144 * D.p2 ^ 5 := by ring
      omega
    have h3 : 144 * D.p2 ^ 5 < D.p2 ^ 7 := by
      have h144 : 144 < D.p2 ^ 2 := by nlinarith only [hp2_13]
      have hm := Nat.mul_lt_mul_of_pos_right h144 (pow_pos D.hp2.pos 5)
      have : D.p2 ^ 2 * D.p2 ^ 5 = D.p2 ^ 7 := by ring
      omega
    exact le_of_pow_lt_pow D.hp2.two_le (lt_trans h1 (lt_trans h2 h3))
  have hb1 : (D.c1 : ℚ) / D.p1 < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr D.hp1.pos)]
    exact_mod_cast C.maxVal_lt_prime D.hp1
  have hb2 : (D.c2 : ℚ) / D.p2 ≤ 6 / 13 := by
    simpa using frac_le_of_le hc2_le6 hp2_13 (by omega : 0 < 13)
  have hb3 : (D.c3 : ℚ) / D.p3 ≤ 5 / 17 := by
    simpa using frac_le_of_le hc3_le5 hp3_17 (by omega : 0 < 17)
  have hb4 : (D.c4 : ℚ) / D.p4 ≤ 3 / 19 := by
    simpa using frac_le_of_le D.c4_le3 hp4_19 (by omega : 0 < 19)
  linarith [D.ineq1]

/-- Case A of Theorem 7.7: `p1 ≠ 2`. -/
private theorem p1_ne_two : D.p1 ≠ 2 := by
  intro hp1_eq2
  have hp2_le11 := D.p2_le11
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  by_cases hp3_11 : 11 ≤ D.p3
  · obtain ⟨hc3_le5, _⟩ := D.big_p3 hp3_11
    have hp3_lt16 : D.p3 < 16 := by
      have hpos2 : (0 : ℚ) < (1 : ℚ) / D.p2 :=
        div_pos zero_lt_one (Nat.cast_pos.mpr D.hp2.pos)
      have hlhs : ((1 : ℕ) : ℚ) / (2 : ℕ) ≤ (1 : ℚ) / D.p1 + (1 : ℚ) / D.p2 := by
        rw [hp1_eq2]; simp only [Nat.cast_ofNat, Nat.cast_one]; linarith
      have := D.p3_lt_of_ineq3_le (by omega) hlhs hc3_le5
      omega
    have hp3_cases : D.p3 = 11 ∨ D.p3 = 13 := by
      have hp3_p := D.hp3
      interval_cases D.p3 <;> first | omega | norm_num at hp3_p
    rcases hp3_cases with hp3_11' | hp3_13
    · -- `p3 = 11`, `p2 ≤ 7`, `p4 ≥ 13`
      have hp2_le7 : D.p2 ≤ 7 := by
        have h8 : D.p2 ≠ 8 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
        have h9 : D.p2 ≠ 9 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
        have h10 : D.p2 ≠ 10 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
        omega
      have hp4_13 : 13 ≤ D.p4 := by
        have : D.p4 ≠ 12 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hp4_lt462 : D.p4 < 462 := by
        have h4 := D.p4_lt_3
        rw [hp1_eq2, hp3_11'] at h4
        nlinarith only [h4, hp2_le7]
      have hc3_le4 : D.c3 ≤ 4 := by
        have hcr3 := D.cr3_coarse
        rw [hp1_eq2, hp3_11'] at hcr3
        have : 11 ^ D.c3 < 11 ^ 5 := by nlinarith only [hcr3, hp2_le7, hp4_lt462]
        exact le_of_pow_lt_pow (by omega) this
      have hlt := D.ineq3_ub 4 3 11 13 hc3_le4 D.c4_le3 (by omega) hp4_13 (by omega) (by omega)
      rw [hp1_eq2] at hlt
      have hp2_le : (1 : ℚ) / 7 ≤ (1 : ℚ) / D.p2 :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr D.hp2.pos) (by exact_mod_cast hp2_le7)
      norm_num at hlt hp2_le; linarith
    · -- `p3 = 13`, `p2 ≤ 11`, `p4 ≥ 17`
      have hp4_17 : 17 ≤ D.p4 := by
        have h14 : D.p4 ≠ 14 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h15 : D.p4 ≠ 15 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h16 : D.p4 ≠ 16 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hlt := D.ineq3_ub 5 3 13 17 hc3_le5 D.c4_le3 (by omega) hp4_17 (by omega) (by omega)
      rw [hp1_eq2] at hlt
      have hp2_le : (1 : ℚ) / 11 ≤ (1 : ℚ) / D.p2 :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr D.hp2.pos) (by exact_mod_cast hp2_le11)
      norm_num at hlt hp2_le; linarith
  · -- `p1 = 2`, `p3 ≤ 7`: `(2, 3, 7)`, `(2, 5, 7)`, `(2, 3, 5)`
    have hp23 : (D.p2 = 3 ∧ D.p3 = 7) ∨ (D.p2 = 5 ∧ D.p3 = 7) ∨ (D.p2 = 3 ∧ D.p3 = 5) := by
      have h4 : D.p2 ≠ 4 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
      have h6 : D.p2 ≠ 6 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
      have h4' : D.p3 ≠ 4 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h6' : D.p3 ≠ 6 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h8' : D.p3 ≠ 8 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h9' : D.p3 ≠ 9 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h10' : D.p3 ≠ 10 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      omega
    rcases hp23 with ⟨hp2_eq, hp3_eq⟩ | ⟨hp2_eq, hp3_eq⟩ | ⟨hp2_eq, hp3_eq⟩
    · -- `(2, 3, 7)`
      have hp4_11 : 11 ≤ D.p4 := by
        have h8 : D.p4 ≠ 8 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h9 : D.p4 ≠ 9 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h10 : D.p4 ≠ 10 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hc1 := D.c1_le; have hc2 := D.c2_le; have hc3 := D.c3_le
      have hB4 := D.cr4_2' (M1 := 1) (M2 := 2) (M3 := 6) (by omega) (by omega) (by omega)
      rw [hp1_eq2, hp2_eq, hp3_eq] at hB4
      have hp4_le85 : D.p4 ^ D.c4 ≤ 85 := by omega
      have hc4_1 : D.c4 ≤ 1 :=
        le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 86) hp4_11 (by norm_num : 86 ≤ 11 ^ 2)
          (by omega)
      have hp4_le85' : D.p4 ≤ 85 := le_trans D.p4_le_pow hp4_le85
      have hB3 := D.cr3_2' (M1 := 1) (M2 := 2) (M4 := 1) (by omega) (by omega) hc4_1
      rw [hp1_eq2, hp2_eq, hp3_eq] at hB3
      have hc3_3 : D.c3 ≤ 3 := le_of_pow_lt_pow (by omega) (by omega : 7 ^ D.c3 < 7 ^ 4)
      have := D.sum_ub 1 2 3 1 2 3 7 11 (by omega) (by omega) hc3_3 hc4_1
        (by omega) (by omega) (by omega) hp4_11 (by omega) (by omega) (by omega) (by omega)
      norm_num at this
    · -- `(2, 5, 7)`
      have hp4_11 : 11 ≤ D.p4 := by
        have h8 : D.p4 ≠ 8 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h9 : D.p4 ≠ 9 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h10 : D.p4 ≠ 10 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hc1 := D.c1_le; have hc2 := D.c2_le; have hc3 := D.c3_le
      have hB4 := D.cr4_2' (M1 := 1) (M2 := 4) (M3 := 6) (by omega) (by omega) (by omega)
      rw [hp1_eq2, hp2_eq, hp3_eq] at hB4
      have hp4_le151 : D.p4 ^ D.c4 ≤ 151 := by omega
      have hc4_2 : D.c4 ≤ 2 :=
        le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 152) hp4_11 (by norm_num : 152 ≤ 11 ^ 3)
          (by omega)
      have hp4_le151' : D.p4 ≤ 151 := le_trans D.p4_le_pow hp4_le151
      have hB3 := D.cr3_2' (M1 := 1) (M2 := 4) (M4 := 2) (by omega) (by omega) hc4_2
      rw [hp1_eq2, hp2_eq, hp3_eq] at hB3
      have hc3_3 : D.c3 ≤ 3 := le_of_pow_lt_pow (by omega) (by omega : 7 ^ D.c3 < 7 ^ 4)
      have := D.sum_ub 1 4 3 2 2 5 7 11 (by omega) (by omega) hc3_3 hc4_2
        (by omega) (by omega) (by omega) hp4_11 (by omega) (by omega) (by omega) (by omega)
      norm_num at this
    · -- `(2, 3, 5)`
      have hc1 := D.c1_le; have hc2 := D.c2_le; have hc3 := D.c3_le
      have hB4 := D.cr4_2' (M1 := 1) (M2 := 2) (M3 := 4) (by omega) (by omega) (by omega)
      rw [hp1_eq2, hp2_eq, hp3_eq] at hB4
      have hp4_le59 : D.p4 ^ D.c4 ≤ 59 := by omega
      have hp4_7 := D.p4_ge7
      have hc4_2 : D.c4 ≤ 2 :=
        le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 60) hp4_7 (by norm_num : 60 ≤ 7 ^ 3)
          (by omega)
      have hp4_le59' : D.p4 ≤ 59 := le_trans D.p4_le_pow hp4_le59
      have hB3 := D.cr3_2' (M1 := 1) (M2 := 2) (M4 := 2) (by omega) (by omega) hc4_2
      rw [hp1_eq2, hp2_eq, hp3_eq] at hB3
      by_cases hp4_11 : 11 ≤ D.p4
      · have hc4_1 : D.c4 ≤ 1 :=
          le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 60) hp4_11 (by norm_num : 60 ≤ 11 ^ 2)
            (by omega)
        have hc3_3 : D.c3 ≤ 3 := le_of_pow_lt_pow (by omega) (by omega : 5 ^ D.c3 < 5 ^ 4)
        have := D.sum_ub 1 2 3 1 2 3 5 11 (by omega) (by omega) hc3_3 hc4_1
          (by omega) (by omega) (by omega) hp4_11 (by omega) (by omega) (by omega) (by omega)
        norm_num at this
      · have hp4_eq7 : D.p4 = 7 := by
          have h8 : D.p4 ≠ 8 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          have h9 : D.p4 ≠ 9 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          have h10 : D.p4 ≠ 10 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          omega
        rw [hp4_eq7] at hB3
        have hc3_2 : D.c3 ≤ 2 := le_of_pow_lt_pow (by omega) (by omega : 5 ^ D.c3 < 5 ^ 3)
        have := D.sum_ub 1 2 2 2 2 3 5 7 (by omega) (by omega) hc3_2 hc4_2
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        norm_num at this

/-- Case B of Theorem 7.7: when `p1 ≥ 3`, `p2 ≠ 11`. -/
private theorem p2_ne_eleven : D.p2 ≠ 11 := by
  intro hp2_eq11
  have hp1_3 : 3 ≤ D.p1 := by have := D.hp1.two_le; have := D.p1_ne_two; omega
  have h12 := D.h12; have h23 := D.h23; have h34 := D.h34
  have hp3_13 : 13 ≤ D.p3 := by
    have : D.p3 ≠ 12 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    omega
  have hp4_17 : 17 ≤ D.p4 := by
    have h14 : D.p4 ≠ 14 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
    have h15 : D.p4 ≠ 15 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
    have h16 : D.p4 ≠ 16 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
    omega
  obtain ⟨hc3_le5, _⟩ := D.big_p3 (by omega)
  have hp1_lt11 : D.p1 < 11 := by omega
  have hp1_cases : D.p1 = 3 ∨ D.p1 = 5 ∨ D.p1 = 7 := by
    have hp1_p := D.hp1
    interval_cases D.p1 <;> first | omega | norm_num at hp1_p
  rcases hp1_cases with hp1_eq | hp1_eq | hp1_eq
  · -- `(3, 11)`
    have hp3_lt19 : D.p3 < 19 := by
      have := D.p3_lt_of_ineq3_le (num := 14) (den := 33) (by omega)
        (by rw [hp1_eq, hp2_eq11]; norm_num) hc3_le5
      omega
    have hp3_cases : D.p3 = 13 ∨ D.p3 = 17 := by
      have hp3_p := D.hp3
      interval_cases D.p3 <;> first | omega | norm_num at hp3_p
    rcases hp3_cases with hp3_eq | hp3_eq
    · -- `(3, 11, 13)`
      have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq11, hp3_eq] at hcr4
      have hp4_lt : D.p4 < 1001 := by have := D.p4_le_pow; omega
      have hc4_2 : D.c4 ≤ 2 :=
        le_of_pow_lt_const hcr4 hp4_17 (by norm_num : (2 * 3 + 1) * 11 * 13 ≤ 17 ^ 3) (by omega)
      have hcr2 := D.cr2_sharp; rw [hp1_eq, hp2_eq11, hp3_eq] at hcr2
      have hc2_4 : D.c2 ≤ 4 := le_of_pow_lt_pow (p := 11) (by omega) (by
        have : 11 ^ D.c2 < 11 ^ 5 := by nlinarith only [hcr2, hp4_lt]
        exact this)
      have hc1 := D.c1_le
      have := D.sum_ub 2 4 5 2 3 11 13 17 (by omega) hc2_4 hc3_le5 hc4_2
        (by omega) (by omega) (by omega) hp4_17 (by omega) (by omega) (by omega) (by omega)
      norm_num at this
    · -- `(3, 11, 17)`
      have hp4_19 : 19 ≤ D.p4 := by
        have : D.p4 ≠ 18 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq11, hp3_eq] at hcr4
      have hc4_2 : D.c4 ≤ 2 :=
        le_of_pow_lt_const hcr4 hp4_19 (by norm_num : (2 * 3 + 1) * 11 * 17 ≤ 19 ^ 3) (by omega)
      have := D.ineq3_ub 5 2 17 19 hc3_le5 hc4_2 (by omega) hp4_19 (by omega) (by omega)
      rw [hp1_eq, hp2_eq11] at this
      norm_num at this
  · -- `(5, 11)`
    have hp3_le23 : D.p3 ≤ 23 := by
      have := D.p3_lt_of_ineq3_le (num := 16) (den := 55) (by omega)
        (by rw [hp1_eq, hp2_eq11]; norm_num) hc3_le5
      have h24 : D.p3 ≠ 24 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h25 : D.p3 ≠ 25 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h26 : D.p3 ≠ 26 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h27 : D.p3 ≠ 27 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      omega
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq11] at hcr4
    have hp4_lt : D.p4 < 2783 := by have := D.p4_le_pow; nlinarith only [hcr4, hp3_le23, this]
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const (by nlinarith only [hcr4, hp3_le23] : D.p4 ^ D.c4 < 2783)
        hp4_17 (by norm_num : 2783 ≤ 17 ^ 3) (by omega)
    have hcr2 := D.cr2_sharp; rw [hp1_eq, hp2_eq11] at hcr2
    have hc2_5 : D.c2 ≤ 5 := le_of_pow_lt_pow (p := 11) (by omega) (by
      have : 11 ^ D.c2 < 11 ^ 6 := by nlinarith only [hcr2, hp3_le23, hp4_lt]
      exact this)
    have hc1 := D.c1_le
    have := D.sum_ub 4 5 5 2 5 11 13 17 (by omega) hc2_5 hc3_le5 hc4_2
      (by omega) (by omega) hp3_13 hp4_17 (by omega) (by omega) (by omega) (by omega)
    norm_num at this
  · -- `(7, 11)`
    have hp3_le31 : D.p3 ≤ 31 := by
      have := D.p3_lt_of_ineq3_le (num := 18) (den := 77) (by omega)
        (by rw [hp1_eq, hp2_eq11]; norm_num) hc3_le5
      have h32 : D.p3 ≠ 32 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h33 : D.p3 ≠ 33 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      have h34' : D.p3 ≠ 34 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
      omega
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq11] at hcr4
    have hp4_lt : D.p4 < 5115 := by have := D.p4_le_pow; nlinarith only [hcr4, hp3_le31, this]
    have hc4_2 : D.c4 ≤ 2 := by
      by_cases hp3_17 : 17 ≤ D.p3
      · have hp4_19 : 19 ≤ D.p4 := by
          have : D.p4 ≠ 18 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          omega
        exact le_of_pow_lt_const (by nlinarith only [hcr4, hp3_le31] : D.p4 ^ D.c4 < 5115)
          hp4_19 (by norm_num : 5115 ≤ 19 ^ 3) (by omega)
      · have hp3_13' : D.p3 = 13 := by
          have h14 : D.p3 ≠ 14 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
          have h15 : D.p3 ≠ 15 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
          have h16 : D.p3 ≠ 16 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
          omega
        rw [hp3_13'] at hcr4
        exact le_of_pow_lt_const hcr4 hp4_17 (by norm_num : (2 * 7 + 1) * 11 * 13 ≤ 17 ^ 3)
          (by omega)
    have hcr2 := D.cr2_sharp; rw [hp1_eq, hp2_eq11] at hcr2
    have hc2_6 : D.c2 ≤ 6 := le_of_pow_lt_pow (p := 11) (by omega) (by
      have : 11 ^ D.c2 < 11 ^ 7 := by nlinarith only [hcr2, hp3_le31, hp4_lt]
      exact this)
    have hc1 := D.c1_le
    have := D.sum_ub 6 6 5 2 7 11 13 17 (by omega) hc2_6 hc3_le5 hc4_2
      (by omega) (by omega) hp3_13 hp4_17 (by omega) (by omega) (by omega) (by omega)
    norm_num at this

/-- Case C1 of Theorem 7.7: `(p1, p2) ≠ (3, 7)`. -/
private theorem not_3_7 (hp1_eq : D.p1 = 3) (hp2_eq : D.p2 = 7) : False := by
  have h23 := D.h23; have h34 := D.h34
  have hp3_11 : 11 ≤ D.p3 := by
    have h8 : D.p3 ≠ 8 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    have h9 : D.p3 ≠ 9 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    have h10 : D.p3 ≠ 10 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    omega
  obtain ⟨hc3_le5, _⟩ := D.big_p3 hp3_11
  have hp3_lt17 : D.p3 < 17 := by
    have := D.p3_lt_of_ineq3_le (num := 10) (den := 21) (by omega)
      (by rw [hp1_eq, hp2_eq]; norm_num) hc3_le5
    omega
  have hp3_cases : D.p3 = 11 ∨ D.p3 = 13 := by
    have hp3_p := D.hp3
    interval_cases D.p3 <;> first | omega | norm_num at hp3_p
  rcases hp3_cases with hp3_eq | hp3_eq
  · -- `(3, 7, 11)`
    have hp4_13 : 13 ≤ D.p4 := by
      have : D.p4 ≠ 12 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      omega
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr4
    have hp4_lt : D.p4 < 539 := by have := D.p4_le_pow; omega
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const hcr4 hp4_13 (by norm_num : (2 * 3 + 1) * 7 * 11 ≤ 13 ^ 3) (by omega)
    have hcr3 := D.cr3_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr3
    have hc3_4 : D.c3 ≤ 4 := le_of_pow_lt_pow (p := 11) (by omega) (by
      have : 11 ^ D.c3 < 11 ^ 5 := by nlinarith only [hcr3, hp4_lt]
      exact this)
    by_cases hp4_29 : 29 ≤ D.p4
    · have hc4_1 : D.c4 ≤ 1 :=
        le_of_pow_lt_const hcr4 hp4_29 (by norm_num : (2 * 3 + 1) * 7 * 11 ≤ 29 ^ 2) (by omega)
      have := D.ineq3_ub 4 1 11 29 hc3_4 hc4_1 (by omega) hp4_29 (by omega) (by omega)
      rw [hp1_eq, hp2_eq] at this
      norm_num at this
    · have hp4_le23 : D.p4 ≤ 23 := by
        have h24 : D.p4 ≠ 24 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h25 : D.p4 ≠ 25 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h26 : D.p4 ≠ 26 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h27 : D.p4 ≠ 27 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h28 : D.p4 ≠ 28 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hc3_2 : D.c3 ≤ 2 := le_of_pow_lt_pow (p := 11) (by omega) (by
        have : 11 ^ D.c3 < 11 ^ 3 := by nlinarith only [hcr3, hp4_le23]
        exact this)
      have := D.ineq3_ub 2 2 11 13 hc3_2 hc4_2 (by omega) hp4_13 (by omega) (by omega)
      rw [hp1_eq, hp2_eq] at this
      norm_num at this
  · -- `(3, 7, 13)`
    have hp4_17 : 17 ≤ D.p4 := by
      have h14 : D.p4 ≠ 14 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      have h15 : D.p4 ≠ 15 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      have h16 : D.p4 ≠ 16 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      omega
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr4
    have hp4_lt : D.p4 < 637 := by have := D.p4_le_pow; omega
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const hcr4 hp4_17 (by norm_num : (2 * 3 + 1) * 7 * 13 ≤ 17 ^ 3) (by omega)
    have hcr3 := D.cr3_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr3
    have hc3_4 : D.c3 ≤ 4 := le_of_pow_lt_pow (p := 13) (by omega) (by
      have : 13 ^ D.c3 < 13 ^ 5 := by nlinarith only [hcr3, hp4_lt]
      exact this)
    have := D.ineq3_ub 4 2 13 17 hc3_4 hc4_2 (by omega) hp4_17 (by omega) (by omega)
    rw [hp1_eq, hp2_eq] at this
    norm_num at this

/-- Case C2 of Theorem 7.7: `(p1, p2) ≠ (5, 7)`. -/
private theorem not_5_7 (hp1_eq : D.p1 = 5) (hp2_eq : D.p2 = 7) : False := by
  have h23 := D.h23; have h34 := D.h34
  have hp3_11 : 11 ≤ D.p3 := by
    have h8 : D.p3 ≠ 8 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    have h9 : D.p3 ≠ 9 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    have h10 : D.p3 ≠ 10 := by intro h; have := D.hp3; rw [h] at this; norm_num at this
    omega
  obtain ⟨hc3_le5, _⟩ := D.big_p3 hp3_11
  have hp3_le23 : D.p3 ≤ 23 := by
    have := D.p3_lt_of_ineq3_le (num := 12) (den := 35) (by omega)
      (by rw [hp1_eq, hp2_eq]; norm_num) hc3_le5
    omega
  by_cases hp3_17 : 17 ≤ D.p3
  · have hp4_19 : 19 ≤ D.p4 := by
      have : D.p4 ≠ 18 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      omega
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq] at hcr4
    have hp4_lt : D.p4 < 1771 := by have := D.p4_le_pow; nlinarith only [hcr4, hp3_le23, this]
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const (by nlinarith only [hcr4, hp3_le23] : D.p4 ^ D.c4 < 1771)
        hp4_19 (by norm_num : 1771 ≤ 19 ^ 3) (by omega)
    have hcr3 := D.cr3_sharp; rw [hp1_eq, hp2_eq] at hcr3
    have hc3_4 : D.c3 ≤ 4 :=
      le_of_pow_lt_const (by nlinarith only [hcr3, hp4_lt] : D.p3 ^ D.c3 < 136367)
        hp3_17 (by norm_num : 136367 ≤ 17 ^ 5) (by omega)
    have := D.ineq3_ub 4 2 17 19 hc3_4 hc4_2 hp3_17 hp4_19 (by omega) (by omega)
    rw [hp1_eq, hp2_eq] at this
    norm_num at this
  · have hp3_cases : D.p3 = 11 ∨ D.p3 = 13 := by
      have hp3_p := D.hp3
      interval_cases D.p3 <;> first | omega | norm_num at hp3_p
    rcases hp3_cases with hp3_eq | hp3_eq
    · -- `(5, 7, 11)`
      have hp4_13 : 13 ≤ D.p4 := by
        have : D.p4 ≠ 12 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr4
      have hp4_lt : D.p4 < 847 := by have := D.p4_le_pow; omega
      have hc4_2 : D.c4 ≤ 2 :=
        le_of_pow_lt_const hcr4 hp4_13 (by norm_num : (2 * 5 + 1) * 7 * 11 ≤ 13 ^ 3) (by omega)
      have hcr3 := D.cr3_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr3
      have hc3_4 : D.c3 ≤ 4 := le_of_pow_lt_pow (p := 11) (by omega) (by
        have : 11 ^ D.c3 < 11 ^ 5 := by nlinarith only [hcr3, hp4_lt]
        exact this)
      have hc1 := D.c1_le; have hc2 := D.c2_le
      have hB4 := D.cr4_2' (M1 := 4) (M2 := 6) (M3 := 4) (by omega) (by omega) hc3_4
      rw [hp1_eq, hp2_eq, hp3_eq] at hB4
      have hp4_le673 : D.p4 ^ D.c4 ≤ 673 := by omega
      have hp4_le673' : D.p4 ≤ 673 := le_trans D.p4_le_pow hp4_le673
      have hB2 := D.cr2_2' (M1 := 4) (M3 := 4) (M4 := 2) (by omega) hc3_4 hc4_2
      rw [hp1_eq, hp2_eq, hp3_eq] at hB2
      by_cases hp4_29 : 29 ≤ D.p4
      · have hc4_1 : D.c4 ≤ 1 :=
          le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 674) hp4_29 (by norm_num : 674 ≤ 29 ^ 2)
            (by omega)
        have hc2_5 : D.c2 ≤ 5 := le_of_pow_lt_pow (p := 7) (by omega) (by omega : 7 ^ D.c2 < 7 ^ 6)
        have := D.sum_ub 4 5 4 1 5 7 11 29 (by omega) hc2_5 hc3_4 hc4_1
          (by omega) (by omega) (by omega) hp4_29 (by omega) (by omega) (by omega) (by omega)
        norm_num at this
      · have hp4_le23 : D.p4 ≤ 23 := by
          have h24 : D.p4 ≠ 24 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          have h25 : D.p4 ≠ 25 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          have h26 : D.p4 ≠ 26 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          have h27 : D.p4 ≠ 27 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          have h28 : D.p4 ≠ 28 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
          omega
        have hc2_3 : D.c2 ≤ 3 := le_of_pow_lt_pow (p := 7) (by omega) (by omega : 7 ^ D.c2 < 7 ^ 4)
        have := D.sum_ub 4 3 4 2 5 7 11 13 (by omega) hc2_3 hc3_4 hc4_2
          (by omega) (by omega) (by omega) hp4_13 (by omega) (by omega) (by omega) (by omega)
        norm_num at this
    · -- `(5, 7, 13)`
      have hp4_17 : 17 ≤ D.p4 := by
        have h14 : D.p4 ≠ 14 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h15 : D.p4 ≠ 15 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h16 : D.p4 ≠ 16 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr4
      have hp4_lt : D.p4 < 1001 := by have := D.p4_le_pow; omega
      have hc4_2 : D.c4 ≤ 2 :=
        le_of_pow_lt_const hcr4 hp4_17 (by norm_num : (2 * 5 + 1) * 7 * 13 ≤ 17 ^ 3) (by omega)
      have hcr3 := D.cr3_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr3
      have hc3_4 : D.c3 ≤ 4 := le_of_pow_lt_pow (p := 13) (by omega) (by
        have : 13 ^ D.c3 < 13 ^ 5 := by nlinarith only [hcr3, hp4_lt]
        exact this)
      by_cases hp4_37 : 37 ≤ D.p4
      · have hc4_1 : D.c4 ≤ 1 :=
          le_of_pow_lt_const hcr4 hp4_37 (by norm_num : (2 * 5 + 1) * 7 * 13 ≤ 37 ^ 2) (by omega)
        have := D.ineq3_ub 4 1 13 37 hc3_4 hc4_1 (by omega) hp4_37 (by omega) (by omega)
        rw [hp1_eq, hp2_eq] at this
        norm_num at this
      · by_cases hp4_19 : 19 ≤ D.p4
        · have hp4_le31 : D.p4 ≤ 31 := by
            have h32 : D.p4 ≠ 32 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
            have h33 : D.p4 ≠ 33 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
            have h34' : D.p4 ≠ 34 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
            have h35 : D.p4 ≠ 35 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
            have h36 : D.p4 ≠ 36 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
            omega
          have hc3_3 : D.c3 ≤ 3 := le_of_pow_lt_pow (p := 13) (by omega) (by
            have : 13 ^ D.c3 < 13 ^ 4 := by nlinarith only [hcr3, hp4_le31]
            exact this)
          have := D.ineq3_ub 3 2 13 19 hc3_3 hc4_2 (by omega) hp4_19 (by omega) (by omega)
          rw [hp1_eq, hp2_eq] at this
          norm_num at this
        · have hp4_eq17 : D.p4 = 17 := by
            have : D.p4 ≠ 18 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
            omega
          rw [hp4_eq17] at hcr3
          have hc3_2 : D.c3 ≤ 2 :=
            le_of_pow_lt_pow (p := 13) (by omega) (by omega : 13 ^ D.c3 < 13 ^ 3)
          have := D.ineq3_ub 2 2 13 17 hc3_2 hc4_2 (by omega) (by omega) (by omega) (by omega)
          rw [hp1_eq, hp2_eq] at this
          norm_num at this

/-- Case C3 of Theorem 7.7: `(p1, p2) ≠ (3, 5)` (including the final `(3, 5, 7, p4)` equation
`(5 e3 + 3 e5) p4 = 2401 - 15 = 2 * 1193`). -/
private theorem not_3_5 (hp1_eq : D.p1 = 3) (hp2_eq : D.p2 = 5) : False := by
  have h23 := D.h23; have h34 := D.h34
  have hp3_cases : D.p3 = 7 ∨ D.p3 = 11 ∨ D.p3 = 13 := by
    by_cases hp3_11 : 11 ≤ D.p3
    · obtain ⟨hc3_le5, _⟩ := D.big_p3 hp3_11
      have hp3_lt15 : D.p3 < 15 := by
        have := D.p3_lt_of_ineq3_le (num := 8) (den := 15) (by omega)
          (by rw [hp1_eq, hp2_eq]; norm_num) hc3_le5
        omega
      have hp3_p := D.hp3
      interval_cases D.p3 <;> first | omega | norm_num at hp3_p
    · have hp3_p := D.hp3
      interval_cases D.p3 <;> first | omega | norm_num at hp3_p
  rcases hp3_cases with hp3_eq | hp3_eq | hp3_eq
  · -- The final triple `(3, 5, 7)`!
    have hp4_11 : 11 ≤ D.p4 := by
      have h8 : D.p4 ≠ 8 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      have h9 : D.p4 ≠ 9 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      have h10 : D.p4 ≠ 10 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      omega
    have hc1 := D.c1_le; have hc2 := D.c2_le; have hc3 := D.c3_le
    have hB4 := D.cr4_2' (M1 := 2) (M2 := 4) (M3 := 6) (by omega) (by omega) (by omega)
    rw [hp1_eq, hp2_eq, hp3_eq] at hB4
    have hp4_le209 : D.p4 ^ D.c4 ≤ 209 := by omega
    have hp4_le209' : D.p4 ≤ 209 := le_trans D.p4_le_pow hp4_le209
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 210) hp4_11 (by norm_num : 210 ≤ 11 ^ 3)
        (by omega)
    by_cases hp4_17 : 17 ≤ D.p4
    · -- `17 ≤ p4 ≤ 209`: `c4 = 1`, `B3 = 2401`, `p4 ∣ 2386 = 2 * 1193`
      have hc4_1 : D.c4 ≤ 1 :=
        le_of_pow_lt_const (by omega : D.p4 ^ D.c4 < 210) hp4_17 (by norm_num : 210 ≤ 17 ^ 2)
          (by omega)
      obtain ⟨j3, hj3, hv30, hdvd3⟩ :=
        C.exists_creation_step (by rw [D.hsupp]; simp : D.p3 ∈ C.support)
      have hsupp3 : C.support = {7, 3, 5, D.p4} := by
        rw [D.hsupp, hp1_eq, hp2_eq, hp3_eq]
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hp3_eq] at hv30 hdvd3
      have hB3 := C.Bfactor_bounds_of_four hj3 hsupp3 (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hv30
      have hB3_le := hB3.2.1 2 4 1
        (by rw [← hp1_eq]; unfold c1 at hc1; omega)
        (by rw [← hp2_eq]; unfold c2 at hc2; omega) hc4_1
      have hB3_ub : Bfactor (C.seq j3) ≤ 22 * D.p4 + 15 := by omega
      have hB3_lt : Bfactor (C.seq j3) < 2 * 7 ^ 4 := by omega
      have hpow3_le : 7 ^ D.c3 ≤ Bfactor (C.seq j3) := by
        unfold c3; rw [hp3_eq]
        exact Nat.le_of_dvd (by have := C.two_le_Bfactor_seq j3; omega) hdvd3
      have hc3_4 : D.c3 ≤ 4 := le_of_pow_lt_pow (by omega) (by omega : 7 ^ D.c3 < 7 ^ 5)
      have hc3_eq4 : D.c3 = 4 := by
        by_contra hne4
        have hc3_3 : D.c3 ≤ 3 := by omega
        have := D.sum_ub 2 4 3 1 3 5 7 17 (by omega) (by omega) hc3_3 hc4_1
          (by omega) (by omega) (by omega) hp4_17 (by omega) (by omega) (by omega) (by omega)
        norm_num at this
      have h2401_dvd : 2401 ∣ Bfactor (C.seq j3) := by
        have h74 : 7 ^ C.maxVal 7 = 2401 := by
          have : C.maxVal 7 = 4 := by rw [← hp3_eq]; exact hc3_eq4
          rw [this]; norm_num
        rwa [h74] at hdvd3
      have hB3_eq2401 : Bfactor (C.seq j3) = 2401 := by
        obtain ⟨m, hm⟩ := h2401_dvd
        have hm_pos : 0 < m := by have := C.two_le_Bfactor_seq j3; omega
        have hm1 : m = 1 := by omega
        omega
      -- Show `(C.seq j3).primeFactors = {3, 5, D.p4}` (else `Bfactor < 2 * 5 * p4 ≤ 2090 < 2401`)
      have hsub3 : (C.seq j3).primeFactors ⊆ {3, 5, D.p4} := by
        intro q hq
        have hqS := C.primeFactors_subset_support j3 hq
        rw [hsupp3] at hqS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqS ⊢
        rcases hqS with rfl | hrest
        · have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq))
          omega
        · exact hrest
      have hpf_full : (C.seq j3).primeFactors = {3, 5, D.p4} := by
        by_contra hne_full
        have hmiss : 3 ∉ (C.seq j3).primeFactors ∨ 5 ∉ (C.seq j3).primeFactors ∨
            D.p4 ∉ (C.seq j3).primeFactors := by
          by_contra hall
          push Not at hall
          apply hne_full
          refine Finset.Subset.antisymm hsub3 fun r hr ↦ ?_
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · exact hall.1
          · exact hall.2.1
          · exact hall.2.2
        have hrad_small : rad (C.seq j3) ≤ 5 * D.p4 := by
          unfold rad
          rcases hmiss with hm | hm | hm
          · have hsub' : (C.seq j3).primeFactors ⊆ {5, D.p4} := fun r hr ↦ by
              have := hsub3 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | hrest
              · exact absurd hr hm
              · exact hrest
            have hdvd' := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub'
            rw [Finset.prod_pair (by omega)] at hdvd'
            exact Nat.le_of_dvd (by omega) hdvd'
          · have hsub' : (C.seq j3).primeFactors ⊆ {3, D.p4} := fun r hr ↦ by
              have := hsub3 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hr hm
              · exact Or.inr rfl
            have hdvd' := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub'
            rw [Finset.prod_pair (by omega)] at hdvd'
            have := Nat.le_of_dvd (by omega) hdvd'
            omega
          · have hsub' : (C.seq j3).primeFactors ⊆ {3, 5} := fun r hr ↦ by
              have := hsub3 hr; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
              rcases this with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact absurd hr hm
            have hdvd' := Finset.prod_dvd_prod_of_subset _ _ (fun x ↦ x) hsub'
            rw [Finset.prod_pair (by omega)] at hdvd'
            have := Nat.le_of_dvd (by omega) hdvd'
            omega
        have hcard_le2 : (C.seq j3).primeFactors.card ≤ 2 := by
          have hlt3 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub3, hne_full⟩)
          have h3 : ({3, 5, D.p4} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
          omega
        have hB_lt2rad : Bfactor (C.seq j3) < 2 * rad (C.seq j3) := by
          unfold Bfactor
          have hterm : ∀ q ∈ (C.seq j3).primeFactors,
              (C.seq j3).factorization q * (rad (C.seq j3) / q) < rad (C.seq j3) := by
            intro q hq
            have hqp := Nat.prime_of_mem_primeFactors hq
            have hvlt := C.factorization_lt_prime j3 hqp
            have hq_dvd : q ∣ rad (C.seq j3) := Finset.dvd_prod_of_mem _ hq
            have hmul : q * (rad (C.seq j3) / q) = rad (C.seq j3) := Nat.mul_div_cancel' hq_dvd
            have hpos_div : 0 < rad (C.seq j3) / q :=
              Nat.div_pos (Nat.le_of_dvd (rad_pos _) hq_dvd) hqp.pos
            conv_rhs => rw [← hmul]
            exact Nat.mul_lt_mul_of_pos_right hvlt hpos_div
          have hsum := Finset.sum_lt_sum_of_nonempty
            (Nat.nonempty_primeFactors.mpr (C.ge_two j3)) hterm
          simp only [Finset.sum_const, smul_eq_mul] at hsum
          have : (C.seq j3).primeFactors.card * rad (C.seq j3) ≤ 2 * rad (C.seq j3) :=
            Nat.mul_le_mul_right _ hcard_le2
          omega
        omega
      -- Exact equation `(5 e3 + 3 e5) * p4 + 15 = 2401`, so `p4 ∣ 2386 = 2 * 1193`
      have hrad3 : rad (C.seq j3) = 15 * D.p4 := by
        unfold rad
        rw [hpf_full, Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)]
        ring
      have he4_eq1 : (C.seq j3).factorization D.p4 = 1 := by
        have hmem4 : D.p4 ∈ (C.seq j3).primeFactors := by rw [hpf_full]; simp
        have hpos : 1 ≤ (C.seq j3).factorization D.p4 :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hmem4))
        have hle := C.le_maxVal hj3 D.p4
        unfold c4 at hc4_1
        omega
      have hB_exact : Bfactor (C.seq j3) =
          (5 * (C.seq j3).factorization 3 + 3 * (C.seq j3).factorization 5) * D.p4 + 15 := by
        unfold Bfactor
        rw [hpf_full, hrad3, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
          he4_eq1]
        have hd3 : 15 * D.p4 / 3 = 5 * D.p4 := by omega
        have hd5 : 15 * D.p4 / 5 = 3 * D.p4 := by omega
        have hd4 : 15 * D.p4 / D.p4 = 15 := Nat.mul_div_cancel 15 D.hp4.pos
        rw [hd3, hd5, hd4]; ring
      have hdvd2386 : D.p4 ∣ 2 * 1193 := by
        refine ⟨5 * (C.seq j3).factorization 3 + 3 * (C.seq j3).factorization 5, ?_⟩
        linarith [hB3_eq2401, hB_exact]
      have h1193 : Nat.Prime 1193 := by norm_num
      rcases D.hp4.dvd_mul.mp hdvd2386 with h2 | h1193d
      · have := (Nat.prime_dvd_prime_iff_eq D.hp4 Nat.prime_two).mp h2; omega
      · have := (Nat.prime_dvd_prime_iff_eq D.hp4 h1193).mp h1193d; omega
    · -- `p4 ∈ {11, 13}`
      have hp4_le13 : D.p4 ≤ 13 := by
        have h14 : D.p4 ≠ 14 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h15 : D.p4 ≠ 15 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        have h16 : D.p4 ≠ 16 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
        omega
      have hB3 := D.cr3_2' (M1 := 2) (M2 := 4) (M4 := 2) (by omega) (by omega) hc4_2
      rw [hp1_eq, hp2_eq, hp3_eq] at hB3
      have hc3_2 : D.c3 ≤ 2 := le_of_pow_lt_pow (by omega) (by omega : 7 ^ D.c3 < 7 ^ 3)
      have := D.sum_ub 2 4 2 2 3 5 7 11 (by omega) (by omega) hc3_2 hc4_2
        (by omega) (by omega) (by omega) hp4_11 (by omega) (by omega) (by omega) (by omega)
      norm_num at this
  · -- `(3, 5, 11)`
    have hp4_13 : 13 ≤ D.p4 := by
      have : D.p4 ≠ 12 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      omega
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr4
    have hp4_lt : D.p4 < 385 := by have := D.p4_le_pow; omega
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const hcr4 hp4_13 (by norm_num : (2 * 3 + 1) * 5 * 11 ≤ 13 ^ 3) (by omega)
    have hcr3 := D.cr3_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr3
    have hc3_3 : D.c3 ≤ 3 := le_of_pow_lt_pow (p := 11) (by omega) (by
      have : 11 ^ D.c3 < 11 ^ 4 := by nlinarith only [hcr3, hp4_lt]
      exact this)
    have := D.ineq3_ub 3 2 11 13 hc3_3 hc4_2 (by omega) hp4_13 (by omega) (by omega)
    rw [hp1_eq, hp2_eq] at this
    norm_num at this
  · -- `(3, 5, 13)`
    have hp4_17 : 17 ≤ D.p4 := by
      have h14 : D.p4 ≠ 14 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      have h15 : D.p4 ≠ 15 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      have h16 : D.p4 ≠ 16 := by intro h; have := D.hp4; rw [h] at this; norm_num at this
      omega
    obtain ⟨hc3_le5, _⟩ := D.big_p3 (by omega)
    have hcr4 := D.cr4_sharp; rw [hp1_eq, hp2_eq, hp3_eq] at hcr4
    have hc4_2 : D.c4 ≤ 2 :=
      le_of_pow_lt_const hcr4 hp4_17 (by norm_num : (2 * 3 + 1) * 5 * 13 ≤ 17 ^ 3) (by omega)
    have := D.ineq3_ub 5 2 13 17 hc3_le5 hc4_2 (by omega) hp4_17 (by omega) (by omega)
    rw [hp1_eq, hp2_eq] at this
    norm_num at this

end FourPrime

/-- **Theorem 7.7 (`|S| ≥ 5`):** No reduced cycle uses `4` or fewer distinct primes.
Consequently, every nontrivial cycle of the arithmetic derivative uses at least `5` distinct
primes (`5 ≤ C.support.card`). -/
theorem five_le_support_card : 5 ≤ C.support.card := by
  have hge4 := C.four_le_support_card
  by_contra hlt5
  have hcard4 : C.support.card = 4 := by omega
  obtain ⟨p1, p2, p3, p4, h12, h23, h34, hsupp⟩ := card_eq_four_ordered hcard4
  let D : FourPrime C :=
    { p1 := p1, p2 := p2, p3 := p3, p4 := p4
      h12 := h12, h23 := h23, h34 := h34
      hp1 := C.prime_of_mem_support (by rw [hsupp]; simp)
      hp2 := C.prime_of_mem_support (by rw [hsupp]; simp)
      hp3 := C.prime_of_mem_support (by rw [hsupp]; simp)
      hp4 := C.prime_of_mem_support (by rw [hsupp]; simp)
      hsupp := hsupp }
  have hp1_3 : 3 ≤ D.p1 := by have := D.hp1.two_le; have := D.p1_ne_two; omega
  have hp2_le7 : D.p2 ≤ 7 := by
    have hle11 := D.p2_le11
    have hne11 := D.p2_ne_eleven
    have h8 : D.p2 ≠ 8 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
    have h9 : D.p2 ≠ 9 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
    have h10 : D.p2 ≠ 10 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
    omega
  have hp12 : (D.p1 = 3 ∧ D.p2 = 7) ∨ (D.p1 = 5 ∧ D.p2 = 7) ∨ (D.p1 = 3 ∧ D.p2 = 5) := by
    have h12' := D.h12
    have h4 : D.p1 ≠ 4 := by intro h; have := D.hp1; rw [h] at this; norm_num at this
    have h6 : D.p1 ≠ 6 := by intro h; have := D.hp1; rw [h] at this; norm_num at this
    have h4' : D.p2 ≠ 4 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
    have h6' : D.p2 ≠ 6 := by intro h; have := D.hp2; rw [h] at this; norm_num at this
    omega
  rcases hp12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact D.not_3_7 h1 h2
  · exact D.not_5_7 h1 h2
  · exact D.not_3_5 h1 h2

end ReducedCycle

end LeanLab.A003415
