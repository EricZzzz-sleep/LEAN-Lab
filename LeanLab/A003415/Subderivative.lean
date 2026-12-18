import LeanLab.A003415.Valuations

/-!
# Arithmetic Subderivatives `D_S`: Complete Trichotomy for `|S| = 1` and `|S| = 2`

For any finite set of primes `S`, the **arithmetic subderivative** is
`subDeriv S n = ∑ p ∈ S ∩ n.primeFactors, n.factorization p * (n / p) = n * ∑_{p ∈ S} v_p(n) / p`
(Haukkanen–Merikoski–Tossavainen 2019; Emmons–Xiao 2022 for `|S| = 1`).

This file formalizes:

* **Basic algebra & Lemma 6.1:** Leibniz rule `subDeriv_mul`, coprime factorization
  `subDeriv_mul_coprime`, and agreement `subDeriv_eq_arithDeriv_of_subset` on `S`-smooth numbers.
* **Emmons–Xiao Complete Trichotomy (`|S| = 1`):** For any prime `p` and `n ≥ 1`,
  - `v_p(n) < p` ⇒ orbit terminates at `0` in `v_p(n) + 1` steps;
  - `p ≤ v_p(n) < 2 * p` ⇒ orbit reaches a nonzero fixed point in `v_p(n) - p` steps;
  - `2 * p ≤ v_p(n)` ⇒ orbit diverges exponentially (`2 ^ k * n ≤ (subDeriv {p})^[k] n`).
  In particular, `subDeriv {p}` has no nontrivial cycles
  (`subDeriv_singleton_no_nontrivial_cycles`).
* **Complete Trichotomy for `|S| = 2`:** For any two distinct primes `q, p`,
  - Fixed points of `subDeriv {q, p}` are exactly `0`, `q^q * m` (`q, p ∤ m`), and
    `p^p * m` (`q, p ∤ m`) (`subDeriv_pair_eq_self_iff`).
  - Every orbit is eventually `0`, eventually a nonzero fixed point, or strictly divergent to `∞`
    (`subDeriv_pair_trichotomy`).
  - Consequently `subDeriv {q, p}` has no nontrivial cycles (`subDeriv_pair_no_nontrivial_cycles`).
-/

namespace LeanLab.A003415

/-! ### Definition and Basic Algebraic Properties of `subDeriv` -/

/-- The arithmetic subderivative `D_S(n) = ∑_{p ∈ S, p ∣ n} v_p(n) * (n / p)`. -/
def subDeriv (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ S ∩ n.primeFactors, n.factorization p * (n / p)

@[simp]
theorem subDeriv_zero (S : Finset ℕ) : subDeriv S 0 = 0 := by
  simp [subDeriv]

@[simp]
theorem subDeriv_one (S : Finset ℕ) : subDeriv S 1 = 0 := by
  simp [subDeriv]

/-- Leibniz rule for any arithmetic subderivative `subDeriv S`. -/
theorem subDeriv_mul (S : Finset ℕ) (m n : ℕ) :
    subDeriv S (m * n) = subDeriv S m * n + m * subDeriv S n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  unfold subDeriv
  have hpf : (m * n).primeFactors = m.primeFactors ∪ n.primeFactors :=
    Nat.primeFactors_mul hm.ne' hn.ne'
  rw [hpf, Finset.inter_union_distrib_left]
  have hsum_split :
      ∑ p ∈ S ∩ m.primeFactors ∪ S ∩ n.primeFactors,
          (m * n).factorization p * (m * n / p) =
      ∑ p ∈ S ∩ m.primeFactors ∪ S ∩ n.primeFactors,
          m.factorization p * (m / p) * n +
      ∑ p ∈ S ∩ m.primeFactors ∪ S ∩ n.primeFactors,
          m * (n.factorization p * (n / p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, add_mul]
    congr 1
    · by_cases hpm : p ∣ m
      · rw [Nat.mul_div_right_comm hpm]; ring
      · have h0 : m.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpm
        simp [h0]
    · by_cases hpn : p ∣ n
      · rw [Nat.mul_div_assoc _ hpn]; ring
      · have h0 : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpn
        simp [h0]
  rw [hsum_split, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine (Finset.sum_subset Finset.subset_union_left fun p _ hp_not ↦ ?_).symm
    have hp_not_m : p ∉ m.primeFactors := fun h ↦
      hp_not (Finset.mem_inter.mpr ⟨(Finset.mem_union.mp ‹_›).elim
        (fun h1 ↦ (Finset.mem_inter.mp h1).1) (fun h2 ↦ (Finset.mem_inter.mp h2).1), h⟩)
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp_not_m)
    simp [h0]
  · refine (Finset.sum_subset Finset.subset_union_right fun p _ hp_not ↦ ?_).symm
    have hp_not_n : p ∉ n.primeFactors := fun h ↦
      hp_not (Finset.mem_inter.mpr ⟨(Finset.mem_union.mp ‹_›).elim
        (fun h1 ↦ (Finset.mem_inter.mp h1).1) (fun h2 ↦ (Finset.mem_inter.mp h2).1), h⟩)
    have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp_not_n)
    simp [h0]

theorem subDeriv_eq_zero_of_not_dvd {S : Finset ℕ} {u : ℕ} (hu : ∀ p ∈ S, ¬ p ∣ u) :
    subDeriv S u = 0 := by
  unfold subDeriv
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hpS : p ∈ S := (Finset.mem_inter.mp hp).1
  have hpdvd : p ∣ u := Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp hp).2
  exact absurd hpdvd (hu p hpS)

/-- **Lemma 6.1:** If `u` is coprime to every prime in `S`, then `D_S(s * u) = D_S(s) * u`. -/
theorem subDeriv_mul_coprime {S : Finset ℕ} {s u : ℕ} (hu : ∀ p ∈ S, ¬ p ∣ u) :
    subDeriv S (s * u) = subDeriv S s * u := by
  rw [subDeriv_mul, subDeriv_eq_zero_of_not_dvd hu, mul_zero, add_zero]

/-- On `S`-smooth numbers (`n.primeFactors ⊆ S`), `subDeriv S n = arithDeriv n`. -/
theorem subDeriv_eq_arithDeriv_of_subset {S : Finset ℕ} {n : ℕ} (hsub : n.primeFactors ⊆ S) :
    subDeriv S n = arithDeriv n := by
  rw [subDeriv, arithDeriv_eq_sum_primeFactors, Finset.inter_eq_right.mpr hsub]

theorem subDeriv_prime_pow {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) (k : ℕ) :
    subDeriv S (p ^ k) = k * p ^ (k - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [subDeriv_eq_arithDeriv_of_subset, arithDeriv_prime_pow hp]
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ p := hqp.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)
    have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd
    rwa [hqp_eq]

theorem subDeriv_prime_pow_self {S : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) :
    subDeriv S (p ^ p) = p ^ p := by
  rw [subDeriv_prime_pow hp hpS p, ← pow_succ', Nat.sub_add_cancel hp.pos]

/-- Explicit formula for a single-prime partial derivative `D_{p}`. -/
theorem subDeriv_singleton {p : ℕ} (hp : p.Prime) (n : ℕ) :
    subDeriv {p} n = n.factorization p * (n / p) := by
  unfold subDeriv
  by_cases hmem : p ∈ n.primeFactors
  · have hinter : ({p} : Finset ℕ) ∩ n.primeFactors = {p} := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hmem⟩⟩
    rw [hinter, Finset.sum_singleton]
  · have hinter : ({p} : Finset ℕ) ∩ n.primeFactors = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
        not_and]
      rintro rfl; exact hmem
    have h0 : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hmem)
    rw [hinter, Finset.sum_empty, h0, zero_mul]

/-- Explicit formula for a two-prime subderivative `D_{q, p}`. -/
theorem subDeriv_pair {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p) (n : ℕ) :
    subDeriv {q, p} n = n.factorization q * (n / q) + n.factorization p * (n / p) := by
  have hunion : ({q, p} : Finset ℕ) = {q} ∪ {p} := rfl
  have hdisj : Disjoint ({q} : Finset ℕ) {p} := Finset.disjoint_singleton.mpr hqp
  unfold subDeriv
  rw [hunion, Finset.union_inter_distrib_right,
    Finset.sum_union (Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj)]
  change subDeriv {q} n + subDeriv {p} n = _
  rw [subDeriv_singleton hq, subDeriv_singleton hp]

/-! ### Monotonicity Above `p ^ p` and General Monotone Orbit Dichotomy -/

/-- If `p ∈ S` is prime and `p ^ p ∣ n`, then `p ^ p ∣ subDeriv S n` and `n ≤ subDeriv S n`. -/
theorem prime_pow_self_dvd_and_le_subDeriv {S : Finset ℕ} {p n : ℕ} (hp : p.Prime)
    (hpS : p ∈ S) (hdvd : p ^ p ∣ n) :
    p ^ p ∣ subDeriv S n ∧ n ≤ subDeriv S n := by
  obtain ⟨r, rfl⟩ := hdvd
  rw [subDeriv_mul, subDeriv_prime_pow_self hp hpS]
  exact ⟨by rw [← mul_add]; exact dvd_mul_right _ _, Nat.le_add_right _ _⟩

/-- If `p ∈ S` is prime and `p ^ p ∣ n`, then `(subDeriv S)^[k] n` is monotone non-decreasing. -/
theorem monotone_subDeriv_of_prime_pow_self_dvd {S : Finset ℕ} {p n : ℕ} (hp : p.Prime)
    (hpS : p ∈ S) (hdvd : p ^ p ∣ n) :
    ∀ k, p ^ p ∣ (subDeriv S)^[k] n ∧ (subDeriv S)^[k] n ≤ (subDeriv S)^[k + 1] n
  | 0 => ⟨hdvd, (prime_pow_self_dvd_and_le_subDeriv hp hpS hdvd).2⟩
  | k + 1 => by
    have hprev := (monotone_subDeriv_of_prime_pow_self_dvd hp hpS hdvd k).1
    have hd_next : p ^ p ∣ (subDeriv S)^[k + 1] n := by
      rw [Function.iterate_succ_apply']
      exact (prime_pow_self_dvd_and_le_subDeriv hp hpS hprev).1
    have hle_next : (subDeriv S)^[k + 1] n ≤ (subDeriv S)^[k + 2] n := by
      rw [Function.iterate_succ_apply' (subDeriv S) (k + 1) n]
      exact (prime_pow_self_dvd_and_le_subDeriv hp hpS hd_next).2
    exact ⟨hd_next, hle_next⟩

/-- Any monotone non-decreasing orbit of `f : ℕ → ℕ` starting from `n > 0` either reaches a
nonzero fixed point or diverges linearly (`∀ k, n + k ≤ f^[k] n`). -/
private theorem dichotomy_of_monotone {f : ℕ → ℕ} {n : ℕ} (hn : 0 < n)
    (hmono : ∀ k, f^[k] n ≤ f^[k + 1] n) :
    (∃ K, 0 < f^[K] n ∧ ∀ k, K ≤ k → f^[k] n = f^[K] n) ∨
    (∀ k, n + k ≤ f^[k] n) := by
  have hge_n : ∀ k, n ≤ f^[k] n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact le_trans ih (hmono k)
  by_cases hfix : ∃ K, f^[K + 1] n = f^[K] n
  · obtain ⟨K, hK⟩ := hfix
    refine Or.inl ⟨K, lt_of_lt_of_le hn (hge_n K), fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [← add_assoc, Function.iterate_succ_apply', ihm (by omega)]
      simpa [Function.iterate_succ_apply'] using hK
  · push Not at hfix
    refine Or.inr fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih =>
      have hlt : f^[k] n < f^[k + 1] n := lt_of_le_of_ne (hmono k) (hfix k).symm
      omega

/-! ### Complete Trichotomy for `|S| = 1` (Emmons–Xiao 2022) -/

/-- Exact fixed points of the partial derivative `subDeriv {p}`: `n = 0` or `v_p(n) = p`. -/
theorem subDeriv_singleton_eq_self_iff {p n : ℕ} (hp : p.Prime) :
    subDeriv {p} n = n ↔ n = 0 ∨ n.factorization p = p := by
  rw [subDeriv_singleton hp]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · right
      have hpos_v : 0 < n.factorization p := by
        by_contra h0
        have hv0 : n.factorization p = 0 := by omega
        rw [hv0, zero_mul] at h
        omega
      have hp_dvd : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr hpos_v
      have hdiv_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hp_dvd) hp.pos
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
      conv_rhs at h => rw [← hmul]
      exact Nat.eq_of_mul_eq_mul_right hdiv_pos h
  · rintro (rfl | hv)
    · simp
    · rw [hv]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hp_dvd : p ∣ n :=
          (hp.dvd_iff_one_le_factorization hn.ne').mpr (by rw [hv]; exact hp.pos)
        exact Nat.mul_div_cancel' hp_dvd

private theorem factorization_subDeriv_singleton {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hpos : 0 < n.factorization p) :
    (subDeriv {p} n).factorization p =
      n.factorization p - 1 + (n.factorization p).factorization p := by
  rw [subDeriv_singleton hp]
  have hp_dvd : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr hpos
  have hdiv0 : n / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd) hp.pos).ne'
  rw [Nat.factorization_mul hpos.ne' hdiv0, Finsupp.add_apply]
  have hdiv_fac : (n / p).factorization p = n.factorization p - 1 := by
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
    have hfac := congrArg (fun x ↦ x.factorization p) hmul
    rw [Nat.factorization_mul hp.ne_zero hdiv0, Finsupp.add_apply, hp.factorization_self] at hfac
    omega
  rw [hdiv_fac, add_comm]

/-- **Emmons–Xiao Case 1 (`v_p(n) < p`):** `(subDeriv {p})^[v_p(n) + 1] n = 0`. -/
theorem subDeriv_singleton_terminates {p n : ℕ} (hp : p.Prime) (hlt : n.factorization p < p) :
    (subDeriv {p})^[n.factorization p + 1] n = 0 := by
  generalize hv : n.factorization p = v at hlt ⊢
  induction v generalizing n with
  | zero =>
    simp [subDeriv_singleton hp, hv]
  | succ v ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hv
    · have hfac : (subDeriv {p} n).factorization p = v := by
        rw [factorization_subDeriv_singleton hp hn.ne' (by omega), hv]
        have hndvd : ¬ p ∣ v + 1 := fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        omega
      rw [Function.iterate_succ_apply]
      exact ih hfac (by omega)

/-- **Emmons–Xiao Case 2 (`p ≤ v_p(n) < 2 * p`):** reaches a nonzero fixed point in
`v_p(n) - p` steps. -/
theorem subDeriv_singleton_eventually_fixed {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hge : p ≤ n.factorization p) (hlt : n.factorization p < 2 * p) :
    0 < (subDeriv {p})^[n.factorization p - p] n ∧
      ∀ k, n.factorization p - p ≤ k →
        (subDeriv {p})^[k] n = (subDeriv {p})^[n.factorization p - p] n := by
  generalize hd : n.factorization p - p = d
  induction d generalizing n with
  | zero =>
    have hv : n.factorization p = p := by omega
    have hfix : subDeriv {p} n = n := (subDeriv_singleton_eq_self_iff hp).mpr (Or.inr hv)
    refine ⟨Nat.pos_of_ne_zero hn, fun k _ ↦ ?_⟩
    simp only [Function.iterate_zero, id_eq]
    have hconst : ∀ m, (subDeriv {p})^[m] n = n := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
    exact hconst k
  | succ d ih =>
    have hv_gt : p < n.factorization p := by omega
    have hp_dvd : p ∣ n := (hp.dvd_iff_one_le_factorization hn).mpr (by have := hp.pos; omega)
    have hstep_pos : 0 < subDeriv {p} n := by
      rw [subDeriv_singleton hp]
      exact Nat.mul_pos (by have := hp.pos; omega)
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hp_dvd) hp.pos)
    have hndvd : ¬ p ∣ n.factorization p := by
      rintro ⟨c, hc⟩
      have : c = 0 ∨ c = 1 ∨ 2 ≤ c := by omega
      rcases this with rfl | rfl | hc2
      · have := hp.pos; omega
      · omega
      · nlinarith only [hc, hc2, hlt, hp.pos]
    have hfac : (subDeriv {p} n).factorization p = n.factorization p - 1 := by
      rw [factorization_subDeriv_singleton hp hn (by have := hp.pos; omega),
        Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    have ⟨hpos', hconst'⟩ := ih hstep_pos.ne' (by omega) (by omega) (by omega)
    refine ⟨by simpa [Function.iterate_succ_apply] using hpos', fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact hconst' m (by omega)

/-- **Emmons–Xiao Case 3 (`2 * p ≤ v_p(n)`):** diverges exponentially (`2 ^ k * n ≤ f^[k] n`). -/
theorem subDeriv_singleton_diverges {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hge : 2 * p ≤ n.factorization p) :
    ∀ k, 2 * p ≤ ((subDeriv {p})^[k] n).factorization p ∧ 2 ^ k * n ≤ (subDeriv {p})^[k] n
  | 0 => by simpa using hge
  | k + 1 => by
    obtain ⟨hv_k, hpow_k⟩ := subDeriv_singleton_diverges hp hn hge k
    set m := (subDeriv {p})^[k] n
    have hm_pos : 0 < m :=
      lt_of_lt_of_le (Nat.mul_pos (pow_pos (by omega : 0 < 2) k) (Nat.pos_of_ne_zero hn)) hpow_k
    have hstep_fac : 2 * p ≤ (subDeriv {p} m).factorization p := by
      rw [factorization_subDeriv_singleton hp hm_pos.ne' (by have := hp.pos; omega)]
      by_cases heq : m.factorization p = 2 * p
      · have hpdvd : p ∣ m.factorization p := by rw [heq]; exact dvd_mul_left p 2
        have hv2 : 1 ≤ (m.factorization p).factorization p :=
          (hp.dvd_iff_one_le_factorization (by have := hp.pos; omega)).mp hpdvd
        omega
      · omega
    have hstep_mul : 2 * m ≤ subDeriv {p} m := by
      rw [subDeriv_singleton hp]
      have hp_dvd : p ∣ m :=
        (hp.dvd_iff_one_le_factorization hm_pos.ne').mpr (by have := hp.pos; omega)
      have hmul : p * (m / p) = m := Nat.mul_div_cancel' hp_dvd
      calc
        2 * m = (2 * p) * (m / p) := by rw [mul_assoc, hmul]
        _ ≤ m.factorization p * (m / p) := Nat.mul_le_mul_right _ hv_k
    rw [Function.iterate_succ_apply']
    refine ⟨hstep_fac, ?_⟩
    calc
      2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hpow_k
      _ ≤ subDeriv {p} m := hstep_mul

/-- **Emmons–Xiao Complete Trichotomy (`|S| = 1`):** Every orbit of `subDeriv {p}` is
eventually `0`, eventually a nonzero fixed point, or exponentially divergent. -/
theorem subDeriv_singleton_trichotomy {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∃ K, ∀ k, K ≤ k → (subDeriv {p})^[k] n = 0) ∨
    (∃ K, 0 < (subDeriv {p})^[K] n ∧ ∀ k, K ≤ k → (subDeriv {p})^[k] n = (subDeriv {p})^[K] n) ∨
    (∀ k, 2 ^ k * n ≤ (subDeriv {p})^[k] n ∧ 0 < n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine Or.inl ⟨0, fun k _ ↦ ?_⟩
    have h0 : ∀ m, (subDeriv {p})^[m] 0 = 0 := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih, subDeriv_zero]
    exact h0 k
  · by_cases h1 : n.factorization p < p
    · refine Or.inl ⟨n.factorization p + 1, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => simpa using subDeriv_singleton_terminates hp h1
      | succ m ihm => rw [← add_assoc, Function.iterate_succ_apply', ihm (by omega), subDeriv_zero]
    · by_cases h2 : n.factorization p < 2 * p
      · exact Or.inr (Or.inl ⟨n.factorization p - p,
          subDeriv_singleton_eventually_fixed hp hn.ne' (by omega) h2⟩)
      · exact Or.inr (Or.inr fun k ↦ ⟨(subDeriv_singleton_diverges hp hn.ne' (by omega) k).2, hn⟩)

/-- `subDeriv {p}` has no nontrivial cycles. -/
theorem subDeriv_singleton_no_nontrivial_cycles {p : ℕ} (hp : p.Prime) {n k : ℕ}
    (hk : 0 < k) (hper : (subDeriv {p})^[k] n = n) : subDeriv {p} n = n := by
  have hmul : ∀ t, (subDeriv {p})^[t * k] n = n := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [add_mul, one_mul, Function.iterate_add_apply, hper, iht]
  rcases subDeriv_singleton_trichotomy hp n with ⟨K, h0⟩ | ⟨K, _, hfix⟩ | hdiv
  · have hK : K ≤ K * k := Nat.le_mul_of_pos_right K hk
    have hn0 : n = 0 := by rw [← hmul K, h0 (K * k) hK]
    subst hn0; simp
  · have hK : K ≤ K * k := Nat.le_mul_of_pos_right K hk
    have h1 : n = (subDeriv {p})^[K] n := (hmul K).symm.trans (hfix (K * k) hK)
    have h2 : subDeriv {p} n = (subDeriv {p})^[K] n := by
      have : subDeriv {p} n = (subDeriv {p})^[K * k + 1] n := by
        rw [Function.iterate_succ_apply', hmul K]
      rw [this, hfix (K * k + 1) (by omega)]
    rw [h2, ← h1]
  · have hstep := (hdiv k).1
    have hn_pos := (hdiv k).2
    rw [hper] at hstep
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    nlinarith only [hstep, hn_pos, h2k]

/-! ### Complete Trichotomy for `|S| = 2` (`subDeriv {q, p}`) -/

/-- Exact fixed points of `subDeriv {q, p}` (for distinct primes `q, p`):
`n = 0`, or `(v_q(n) = q ∧ v_p(n) = 0)`, or `(v_p(n) = p ∧ v_q(n) = 0)`. -/
theorem subDeriv_pair_eq_self_iff {q p n : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p) :
    subDeriv {q, p} n = n ↔
      n = 0 ∨ (n.factorization q = q ∧ n.factorization p = 0) ∨
        (n.factorization p = p ∧ n.factorization q = 0) := by
  rw [subDeriv_pair hq hp hqp]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · right
      set a := n.factorization q
      set b := n.factorization p
      have hQ : (a : ℚ) / (q : ℚ) + (b : ℚ) / (p : ℚ) = 1 := by
        have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        have ha_term : (a : ℚ) * ((n / q : ℕ) : ℚ) = (a : ℚ) / (q : ℚ) * (n : ℚ) := by
          by_cases ha0 : a = 0
          · simp [ha0]
          · have hqd : q ∣ n := (hq.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
            have hm : (n / q) * q = n := Nat.div_mul_cancel hqd
            have hmQ : ((n / q : ℕ) : ℚ) * (q : ℚ) = (n : ℚ) := by exact_mod_cast hm
            rw [div_mul_eq_mul_div, eq_div_iff hqQ]
            linear_combination (a : ℚ) * hmQ
        have hb_term : (b : ℚ) * ((n / p : ℕ) : ℚ) = (b : ℚ) / (p : ℚ) * (n : ℚ) := by
          by_cases hb0 : b = 0
          · simp [hb0]
          · have hpd : p ∣ n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
            have hm : (n / p) * p = n := Nat.div_mul_cancel hpd
            have hmQ : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by exact_mod_cast hm
            rw [div_mul_eq_mul_div, eq_div_iff hpQ]
            linear_combination (b : ℚ) * hmQ
        have hcast : (a : ℚ) * ((n / q : ℕ) : ℚ) + (b : ℚ) * ((n / p : ℕ) : ℚ) = (n : ℚ) := by
          exact_mod_cast h
        rw [ha_term, hb_term, ← add_mul] at hcast
        exact mul_right_cancel₀ hnQ (by simpa using hcast)
      have hnat : a * p + b * q = q * p := by
        have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have h1 : (a : ℚ) * p + (b : ℚ) * q = (q : ℚ) * p := by
          field_simp at hQ; linarith
        exact_mod_cast h1
      have hqa : q ∣ a := by
        have h1 : q ∣ a * p := by
          have : a * p = q * (p - b) := by
            have hb_le : b ≤ p := by nlinarith only [hnat, hq.pos, hp.pos]
            zify [hb_le]; linarith
          exact ⟨p - b, this⟩
        exact ((Nat.coprime_primes hq hp).mpr hqp).dvd_of_dvd_mul_right h1
      have hpb : p ∣ b := by
        have h1 : p ∣ b * q := by
          have : b * q = p * (q - a) := by
            have ha_le : a ≤ q := by nlinarith only [hnat, hq.pos, hp.pos]
            zify [ha_le]; linarith
          exact ⟨q - a, this⟩
        exact ((Nat.coprime_primes hp hq).mpr hqp.symm).dvd_of_dvd_mul_right h1
      obtain ⟨ca, hca⟩ := hqa
      obtain ⟨cb, hcb⟩ := hpb
      have hsum1 : ca + cb = 1 := by
        have hmul : (ca + cb) * (q * p) = 1 * (q * p) := by
          rw [hca, hcb] at hnat; linarith
        exact Nat.eq_of_mul_eq_mul_right (mul_pos hq.pos hp.pos) hmul
      rcases (by omega : (ca = 1 ∧ cb = 0) ∨ (ca = 0 ∧ cb = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | ⟨hvq, hvp⟩ | ⟨hvp, hvq⟩)
    · simp
    · rw [hvq, hvp, zero_mul, add_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.mul_div_cancel'
          ((hq.dvd_iff_one_le_factorization hn.ne').mpr (by rw [hvq]; exact hq.pos))
    · rw [hvp, hvq, zero_mul, zero_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.mul_div_cancel'
          ((hp.dvd_iff_one_le_factorization hn.ne').mpr (by rw [hvp]; exact hp.pos))

private theorem subDeriv_pair_trichotomy_lt {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqp : q < p) (n : ℕ) :
    (∃ K, ∀ k, K ≤ k → (subDeriv {q, p})^[k] n = 0) ∨
    (∃ K, 0 < (subDeriv {q, p})^[K] n ∧
      ∀ k, K ≤ k → (subDeriv {q, p})^[k] n = (subDeriv {q, p})^[K] n) ∨
    (∃ K, ∀ k, (subDeriv {q, p})^[K] n + k ≤ (subDeriv {q, p})^[K + k] n) := by
  let f := subDeriv {q, p}
  have hq_mem : q ∈ ({q, p} : Finset ℕ) := by simp
  have hp_mem : p ∈ ({q, p} : Finset ℕ) := by simp
  have hne : q ≠ p := ne_of_lt hqp
  -- Helper: shift a trichotomy conclusion from `f n` back to `n`
  have hshift : ∀ m,
      ((∃ K, ∀ k, K ≤ k → f^[k] (f m) = 0) ∨
       (∃ K, 0 < f^[K] (f m) ∧ ∀ k, K ≤ k → f^[k] (f m) = f^[K] (f m)) ∨
       (∃ K, ∀ k, f^[K] (f m) + k ≤ f^[K + k] (f m))) →
      ((∃ K, ∀ k, K ≤ k → f^[k] m = 0) ∨
       (∃ K, 0 < f^[K] m ∧ ∀ k, K ≤ k → f^[k] m = f^[K] m) ∨
       (∃ K, ∀ k, f^[K] m + k ≤ f^[K + k] m)) := by
    rintro m (⟨K, h0⟩ | ⟨K, hpos, hfix⟩ | ⟨K, hdiv⟩)
    · refine Or.inl ⟨K + 1, fun k hk ↦ ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      exact h0 j (by omega)
    · refine Or.inr (Or.inl ⟨K + 1,
        by simpa [Function.iterate_succ_apply] using hpos, fun k hk ↦ ?_⟩)
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact hfix j (by omega)
    · refine Or.inr (Or.inr ⟨K + 1, fun k ↦ ?_⟩)
      have hidx : K + 1 + k = (K + k) + 1 := by omega
      rw [hidx, Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact hdiv k
  -- Helper: if `m > 0` and `q ≤ v_q(m) ∨ p ≤ v_p(m)`, monotone dichotomy applies immediately
  have habove : ∀ m, 0 < m → (q ≤ m.factorization q ∨ p ≤ m.factorization p) →
      (∃ K, 0 < f^[K] m ∧ ∀ k, K ≤ k → f^[k] m = f^[K] m) ∨
      (∃ K, ∀ k, f^[K] m + k ≤ f^[K + k] m) := by
    intro m hm hbig
    have hmono : ∀ k, f^[k] m ≤ f^[k + 1] m := by
      rcases hbig with hq_ge | hp_ge
      · have hdvd : q ^ q ∣ m := dvd_trans (pow_dvd_pow q hq_ge) (Nat.ordProj_dvd m q)
        exact fun k ↦ (monotone_subDeriv_of_prime_pow_self_dvd hq hq_mem hdvd k).2
      · have hdvd : p ^ p ∣ m := dvd_trans (pow_dvd_pow p hp_ge) (Nat.ordProj_dvd m p)
        exact fun k ↦ (monotone_subDeriv_of_prime_pow_self_dvd hp hp_mem hdvd k).2
    rcases dichotomy_of_monotone hm hmono with hfix | hdiv
    · exact Or.inl hfix
    · exact Or.inr ⟨0, fun k ↦ by simpa using hdiv k⟩
  -- Strong induction on lexicographic measure `M = n.factorization p * q + n.factorization q`
  suffices hmain : ∀ M n, n.factorization p * q + n.factorization q = M →
      (∃ K, ∀ k, K ≤ k → f^[k] n = 0) ∨
      (∃ K, 0 < f^[K] n ∧ ∀ k, K ≤ k → f^[k] n = f^[K] n) ∨
      (∃ K, ∀ k, f^[K] n + k ≤ f^[K + k] n) from
    hmain (n.factorization p * q + n.factorization q) n rfl
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro m hM
    have hzero : ∀ j, f^[j] 0 = 0 := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ihj => rw [Function.iterate_succ_apply', ihj]; exact subDeriv_zero _
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Or.inl ⟨0, fun k _ ↦ hzero k⟩
    · by_cases hbig : q ≤ m.factorization q ∨ p ≤ m.factorization p
      · exact Or.inr (habove m hm hbig)
      · push Not at hbig
        obtain ⟨ha_lt, hb_lt⟩ := hbig
        set a := m.factorization q
        set b := m.factorization p
        by_cases hb0 : b = 0
        · by_cases ha0 : a = 0
          · -- `a = 0, b = 0` ⇒ `f m = 0`
            have hfm0 : f m = 0 := by
              change subDeriv {q, p} m = 0
              rw [subDeriv_pair hq hp hne]; simp [a, b, ha0, hb0]
            refine Or.inl ⟨1, fun k hk ↦ ?_⟩
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [Function.iterate_succ_apply, hfm0]
            exact hzero j
          · -- `b = 0, 0 < a < q < p` ⇒ `f m = a * (m / q)` has `v_p = 0, v_q = a - 1`
            have hfm_eq : f m = a * (m / q) := by
              change subDeriv {q, p} m = _
              rw [subDeriv_pair hq hp hne]; simp [a, b, hb0]
            have hq_dvd : q ∣ m := (hq.dvd_iff_one_le_factorization hm.ne').mpr (by omega)
            have hdiv0 : m / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hq_dvd) hq.pos).ne'
            have hmul_q : q * (m / q) = m := Nat.mul_div_cancel' hq_dvd
            have hfac_q : (f m).factorization q = a - 1 := by
              rw [hfm_eq, Nat.factorization_mul ha0 hdiv0, Finsupp.add_apply]
              have hnd : ¬ q ∣ a := fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
              rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
              have h1 := congrArg (fun x ↦ x.factorization q) hmul_q
              rw [Nat.factorization_mul hq.ne_zero hdiv0, Finsupp.add_apply,
                hq.factorization_self] at h1
              omega
            have hfac_p : (f m).factorization p = 0 := by
              rw [hfm_eq, Nat.factorization_mul ha0 hdiv0, Finsupp.add_apply]
              have hnd : ¬ p ∣ a := fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
              rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
              have h1 := congrArg (fun x ↦ x.factorization p) hmul_q
              rw [Nat.factorization_mul hq.ne_zero hdiv0, Finsupp.add_apply,
                hq.factorization, Finsupp.single_eq_of_ne hne.symm, zero_add] at h1
              unfold b at hb0
              omega
            exact hshift m (ih ((f m).factorization p * q + (f m).factorization q)
              (by rw [hfac_p, hfac_q]; omega) (f m) rfl)
        · -- `0 < b < p`: check `v_p(f m) = b - 1`
          have hp_dvd : p ∣ m := (hp.dvd_iff_one_le_factorization hm.ne').mpr (by omega)
          have hdivp0 : m / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm hp_dvd) hp.pos).ne'
          have hfm_pos : 0 < f m := by
            change 0 < subDeriv {q, p} m
            rw [subDeriv_pair hq hp hne]
            have : 0 < m.factorization p * (m / p) :=
              Nat.mul_pos (by unfold b at hb0; omega) (Nat.pos_of_ne_zero hdivp0)
            omega
          have hfac_p : (f m).factorization p = b - 1 := by
            by_cases ha0 : a = 0
            · have hfm_eq : f m = b * (m / p) := by
                change subDeriv {q, p} m = _
                rw [subDeriv_pair hq hp hne]; simp [a, b, ha0]
              have hmul_p : p * (m / p) = m := Nat.mul_div_cancel' hp_dvd
              rw [hfm_eq, Nat.factorization_mul hb0 hdivp0, Finsupp.add_apply]
              have hnd : ¬ p ∣ b := fun hd ↦ absurd (Nat.le_of_dvd (by omega) hd) (by omega)
              rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
              have h1 := congrArg (fun x ↦ x.factorization p) hmul_p
              rw [Nat.factorization_mul hp.ne_zero hdivp0, Finsupp.add_apply,
                hp.factorization_self] at h1
              omega
            · -- Both `0 < a < q` and `0 < b < p`: factor `m = q^a * p^b * r` with `q, p ∤ r`
              obtain ⟨r, hr_eq⟩ : ∃ r, m = q ^ a * p ^ b * r := by
                have hcop_pow : Nat.Coprime (q ^ a) (p ^ b) :=
                  ((Nat.coprime_primes hq hp).mpr hne).pow a b
                obtain ⟨r, hr⟩ := hcop_pow.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd m q)
                  (Nat.ordProj_dvd m p)
                exact ⟨r, hr⟩
              have hr0 : r ≠ 0 := by rintro rfl; simp at hr_eq; omega
              have hp_ndvd_r : ¬ p ∣ r := by
                intro hd
                have hpb1 : p ^ (b + 1) ∣ m := by
                  obtain ⟨t, rfl⟩ := hd
                  refine ⟨q ^ a * t, ?_⟩
                  rw [hr_eq, pow_succ]; ring
                have := (hp.pow_dvd_iff_le_factorization hm.ne').mp hpb1
                omega
              have hfm_fac : f m = p ^ (b - 1) * (q ^ (a - 1) * (a * p + b * q) * r) := by
                have hqpow : q ^ a = q ^ (a - 1) * q := by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                have hppow : p ^ b = p ^ (b - 1) * p := by
                  rw [← pow_succ, Nat.sub_add_cancel (by omega)]
                have hmq : m / q = q ^ (a - 1) * p ^ b * r := by
                  apply Nat.eq_of_mul_eq_mul_left hq.pos
                  rw [Nat.mul_div_cancel' ((hq.dvd_iff_one_le_factorization hm.ne').mpr (by omega)),
                    hr_eq, hqpow]; ring
                have hmp : m / p = q ^ a * p ^ (b - 1) * r := by
                  apply Nat.eq_of_mul_eq_mul_left hp.pos
                  rw [Nat.mul_div_cancel' hp_dvd, hr_eq, hppow]; ring
                change subDeriv {q, p} m = _
                rw [subDeriv_pair hq hp hne]
                change a * (m / q) + b * (m / p) = _
                rw [hmq, hmp, hqpow, hppow]; ring
              have hp_ndvd_sum : ¬ p ∣ (a * p + b * q) := by
                intro hd
                have h1 : p ∣ b * q := (Nat.dvd_add_right (dvd_mul_left p a)).mp hd
                rcases hp.dvd_mul.mp h1 with hpb | hpq
                · exact absurd (Nat.le_of_dvd (by omega) hpb) (by omega)
                · exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq).symm
              have hp_ndvd_rest : ¬ p ∣ (q ^ (a - 1) * (a * p + b * q) * r) := by
                intro hd
                rcases hp.dvd_mul.mp hd with h1 | h2
                · rcases hp.dvd_mul.mp h1 with hqpow_d | hsum_d
                  · exact hne
                      ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hqpow_d)).symm
                  · exact hp_ndvd_sum hsum_d
                · exact hp_ndvd_r h2
              have hrest0 : q ^ (a - 1) * (a * p + b * q) * r ≠ 0 := by
                intro h0; exact hp_ndvd_rest (h0 ▸ dvd_zero p)
              rw [hfm_fac, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hrest0,
                Finsupp.add_apply, hp.factorization_pow, Finsupp.single_eq_same,
                Nat.factorization_eq_zero_of_not_dvd hp_ndvd_rest, add_zero]
          by_cases hfq_big : q ≤ (f m).factorization q
          · exact hshift m (Or.inr (habove (f m) hfm_pos (Or.inl hfq_big)))
          · have hlt_M : (f m).factorization p * q + (f m).factorization q < M := by
              rw [hfac_p]
              have h1 : (b - 1) * q + q = b * q := by
                zify [show 1 ≤ b by omega]; ring
              change (b - 1) * q + (f m).factorization q < M
              change b * q + a = M at hM
              omega
            exact hshift m (ih _ hlt_M (f m) rfl)

/-- **Complete Trichotomy for `|S| = 2`:** For any two distinct primes `q, p` and any `n : ℕ`,
the orbit of `n` under `subDeriv {q, p}` is either:
1. eventually `0`,
2. eventually a nonzero fixed point, or
3. strictly divergent to `∞`. -/
theorem subDeriv_pair_trichotomy {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p) (n : ℕ) :
    (∃ K, ∀ k, K ≤ k → (subDeriv {q, p})^[k] n = 0) ∨
    (∃ K, 0 < (subDeriv {q, p})^[K] n ∧
      ∀ k, K ≤ k → (subDeriv {q, p})^[k] n = (subDeriv {q, p})^[K] n) ∨
    (∃ K, ∀ k, (subDeriv {q, p})^[K] n + k ≤ (subDeriv {q, p})^[K + k] n) := by
  rcases lt_or_gt_of_ne hqp with hlt | hgt
  · exact subDeriv_pair_trichotomy_lt hq hp hlt n
  · have hswap : ({q, p} : Finset ℕ) = {p, q} := Finset.pair_comm q p
    rw [hswap]
    exact subDeriv_pair_trichotomy_lt hp hq hgt n

/-- For any two distinct primes `q, p`, `subDeriv {q, p}` has **no nontrivial cycles**. -/
theorem subDeriv_pair_no_nontrivial_cycles {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hqp : q ≠ p)
    {n k : ℕ} (hk : 0 < k) (hper : (subDeriv {q, p})^[k] n = n) :
    subDeriv {q, p} n = n := by
  have hmul : ∀ t, (subDeriv {q, p})^[t * k] n = n := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [add_mul, one_mul, Function.iterate_add_apply, hper, iht]
  rcases subDeriv_pair_trichotomy hq hp hqp n with ⟨K, h0⟩ | ⟨K, _, hfix⟩ | ⟨K, hdiv⟩
  · have hK : K ≤ K * k := Nat.le_mul_of_pos_right K hk
    have hn0 : n = 0 := by rw [← hmul K, h0 (K * k) hK]
    subst hn0; simp
  · have hK : K ≤ K * k := Nat.le_mul_of_pos_right K hk
    have h1 : n = (subDeriv {q, p})^[K] n := (hmul K).symm.trans (hfix (K * k) hK)
    have h2 : subDeriv {q, p} n = (subDeriv {q, p})^[K] n := by
      have : subDeriv {q, p} n = (subDeriv {q, p})^[K * k + 1] n := by
        rw [Function.iterate_succ_apply', hmul K]
      rw [this, hfix (K * k + 1) (by omega)]
    rw [h2, ← h1]
  · -- Pick `t` large enough that `t * k ≥ K + n + 1`, contradicting `(subDeriv {q,p})^[t*k] n = n`
    set t := K + n + 1
    have htk : K + n + 1 ≤ t * k := Nat.le_mul_of_pos_right t hk
    have hstep := hdiv (t * k - K)
    have hadd : K + (t * k - K) = t * k := by omega
    rw [hadd, hmul t] at hstep
    omega

end LeanLab.A003415
