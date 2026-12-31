import Mathlib

/-!
# MATH 147 — Calculus 1

Complete Lean 4 formalization of Chapters 1–7 from the MATH 147 (Calculus 1) lecture notes.

Conventions:
* Definitions from the notes are given as `def`s when Mathlib's version differs
  from the course's, otherwise Mathlib's notion is used directly.
* Each result is tagged in its docstring with its number from the notes
  (e.g. "Theorem 2.3").
-/

open Real Filter Topology Set
open scoped Pointwise

noncomputable section

namespace MATH147

/-! ## Chapter 1: Logic, induction, and the axioms of ℝ -/

/-- Theorem 1.2 : there is no $r \in \mathbb{Q}$ with $r^2 = 2$. -/
theorem no_rat_sq_eq_two : ¬ ∃ r : ℚ, r ^ 2 = 2 := by
  rintro ⟨r, hr⟩
  set p := r.num with hp
  set q := r.den with hq
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have key : p ^ 2 = 2 * (q : ℤ) ^ 2 := by
    have h : ((p : ℚ) / q) ^ 2 = 2 := by rw [hp, hq, Rat.num_div_den]; exact hr
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq0)] at h
    exact_mod_cast h
  have h2p : (2 : ℤ) ∣ p := Int.prime_two.dvd_of_dvd_pow ⟨(q : ℤ) ^ 2, key⟩
  obtain ⟨k, hk⟩ := h2p
  have key2 : (q : ℤ) ^ 2 = 2 * k ^ 2 := by rw [hk] at key; linarith
  have h2q : (2 : ℤ) ∣ (q : ℤ) := Int.prime_two.dvd_of_dvd_pow ⟨k ^ 2, key2⟩
  have h2p' : 2 ∣ p.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr (show (2 : ℤ) ∣ p from ⟨k, hk⟩); simpa using this
  have h2q' : 2 ∣ q := by exact_mod_cast h2q
  have h1 : 2 ∣ Nat.gcd p.natAbs q := Nat.dvd_gcd h2p' h2q'
  rw [r.reduced.gcd_eq_one] at h1
  omega

/-- Theorem 1.3 (Principle of Mathematical Induction, PMI): predicate form on $\{1, 2, \dots\}$. -/
theorem pmi (P : ℕ → Prop) (h1 : P 1) (hstep : ∀ k ≥ 1, P k → P (k + 1)) :
    ∀ n ≥ 1, P n := by
  intro n hn
  -- Induct on n, starting from 1.
  induction n, hn using Nat.le_induction with
  | base =>
    exact h1
  | succ k hk ih =>
    apply hstep
    · exact hk
    · exact ih


/-- Theorem 1.3 (Principle of Mathematical Induction, PMI): set form on $\{1, 2, \dots\}$. -/
theorem pmi_set (S : Set ℕ) (h1 : 1 ∈ S) (hstep : ∀ k ≥ 1, k ∈ S → k + 1 ∈ S) :
    {n : ℕ | 1 ≤ n} ⊆ S := by
  intro n hn
  exact pmi (fun k => k ∈ S) h1 hstep n hn

/-- Theorem 1.4 (Well-Ordering Principle, WOP): every nonempty subset of $\mathbb{N}$ has a
smallest element. -/
theorem wop (S : Set ℕ) (hS : S.Nonempty) : ∃ m ∈ S, ∀ n ∈ S, m ≤ n := by
  by_contra h
  have key : ∀ n : ℕ, ∀ k ≤ n, k ∉ S := by
    intro n
    induction n with
    | zero =>
      intro k hk hkS
      exact h ⟨k, hkS, fun m _ => by omega⟩
    | succ n ih =>
      intro k hk hkS
      refine h ⟨k, hkS, fun m hm => ?_⟩
      by_contra hlt
      exact ih m (by omega) hm
  obtain ⟨a, ha⟩ := hS
  exact key a a le_rfl ha


/-- Theorem 1.9 (Triangle inequality): for all $x, y \in \mathbb{R}$, $|x + y| \le |x| + |y|$. -/
theorem triangle_ineq (x y : ℝ) : |x + y| ≤ |x| + |y| := by
    have hx : -|x| ≤ x := by exact neg_abs_le x
    have hy : -|y| ≤ y := by exact neg_abs_le y
    have hxy : -(|x| + |y|) ≤ x + y := by
        rw [neg_add]
        exact add_le_add hx hy
    have hx2 : x ≤ |x| := by exact le_abs_self x
    have hy2 : y ≤ |y| := by exact le_abs_self y
    have hxy2 : x + y ≤ |x| + |y| := by linarith
    exact abs_le.mpr ⟨hxy, hxy2⟩


/-- Theorem 1.10(a): for all $a, b, c \in \mathbb{R}$, $|a - b| \le |a - c| + |c - b|$. -/
theorem abs_sub_le_insert (a b c : ℝ) : |a - b| ≤ |a - c| + |c - b| := by
    have h: a - b = (a - c) + (c - b) := by ring
    rw [h]
    exact triangle_ineq (a - c) (c - b)

/-- Theorem 1.10(b) (Reverse triangle inequality): for all $x, y \in \mathbb{R}$,
$||x| - |y|| \le |x - y|$. -/
theorem reverse_triangle_ineq (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := by
    have h1 := triangle_ineq (x - y) y
    rw [sub_add_cancel] at h1
    have h2 := triangle_ineq (y - x) x
    rw [sub_add_cancel, abs_sub_comm y x] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem 1.10(c) (Finite triangle inequality): for all $x_1, \dots, x_n \in \mathbb{R}$,
$|x_1 + \dots + x_n| \le |x_1| + \dots + |x_n|$. -/
theorem fin_sum_triangle_ineq (n : ℕ) (x : Fin n → ℝ) :
    |∑ i, x i| ≤ ∑ i, |x i| := by
    induction n with
    | zero =>
        rw [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty, abs_zero]
    | succ k ih =>
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have h1 := triangle_ineq (∑ i : Fin k, x i.castSucc) (x (Fin.last k))
        have h2 := ih (fun i => x i.castSucc)
        linarith


/-- Section 1.5 (Bernoulli's inequality): for $x > -1$ and $n \in \mathbb{N}$,
$(1 + x)^n \ge 1 + n x$. -/
theorem bernoulli_ineq {x : ℝ} (hx : -1 < x) (n : ℕ) :
    1 + (n : ℕ) * x ≤ (1 + x) ^ n := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        have hx_eq : 0 ≤ 1 + x := by linarith
        have h1 := mul_le_mul_of_nonneg_right ih hx_eq
        rw [pow_succ]
        have h2 : (1 + n * x) * (1 + x) = 1 + (n + 1) * x + n * x ^ 2 := by ring
        have h3 : 0 ≤ n * x^2  := by positivity
        rw [h2] at h1
        have h4 : 1 + (n + 1) * x ≤ 1 + (↑n + 1) * x + ↑n * x ^ 2 := by linarith
        push_cast
        nlinarith

/-! ## Chapter 2: Completeness: sup, inf, Archimedes, density -/

/-- Theorem 2.3 (Uniqueness of supremum): a set has at most one supremum. -/
theorem isLUB_unique {S : Set ℝ} {α α' : ℝ} (h₁ : IsLUB S α) (h₂ : IsLUB S α') :
    α = α' := by
    unfold IsLUB at h₁ h₂
    rcases lt_trichotomy (α - α') 0 with h | h | h
    · exfalso
      have h3 : α' ≤ α := h₂.2 h₁.1
      linarith
    · exact sub_eq_zero.mp h
    · exfalso
      have h3 : α ≤ α' := h₁.2 h₂.1
      linarith


/-- Theorem 2.4 ($\varepsilon$-characterization of $\sup$): if $\alpha$ is an upper bound of
$S \ne \emptyset$, then $\alpha = \sup S \iff \forall \varepsilon > 0, \exists y \in S,
\alpha - \varepsilon < y$. -/
theorem isLUB_iff_eps {S : Set ℝ} {α : ℝ} (hS : S.Nonempty) (hα : α ∈ upperBounds S) :
    IsLUB S α ↔ ∀ ε > 0, ∃ y ∈ S, α - ε < y := by
  have _ := hS
  constructor
  · intro h ε hε
    by_contra! hle
    have h1 : α ≤ α - ε := h.2 hle
    linarith
  · intro h
    refine ⟨hα, fun b hb => ?_⟩
    by_contra! hlt
    obtain ⟨y, hyS, hy⟩ := h (α - b) (by linarith)
    have hyb : y ≤ b := hb hyS
    linarith


/-- Definition 2.5 (Least Upper Bound Principle / Completeness Axiom): every nonempty subset of
$\mathbb{R}$ that is bounded above has a supremum in $\mathbb{R}$. -/
theorem lubp {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddAbove S) :
    ∃ α : ℝ, IsLUB S α :=
  ⟨sSup S, isLUB_csSup hS hbdd⟩

/-- Theorem 2.6 (Infimum exists): if $S \ne \emptyset$ is bounded below, then $\inf S$ exists
and $\inf S = -\sup(-S)$. -/
theorem exists_isGLB_and_eq_neg_sSup {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddBelow S) :
    (∃ β : ℝ, IsGLB S β) ∧ sInf S = -sSup (-S) := by
  have hglb : IsGLB S (sInf S) := isGLB_csInf hS hbdd
  refine ⟨⟨sInf S, hglb⟩, ?_⟩
  have hneg_lub : IsLUB (-S) (-sInf S) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx' : -x ∈ S := Set.mem_neg.mp hx
      linarith [hglb.1 hx']
    · intro b hb
      have hlb : -b ∈ lowerBounds S := by
        intro y hy
        have hny : -y ∈ -S := Set.mem_neg.mpr (by simpa using hy)
        linarith [hb hny]
      linarith [hglb.2 hlb]
  have hneg_ne : (-S).Nonempty := by
    obtain ⟨y, hy⟩ := hS
    exact ⟨-y, Set.mem_neg.mpr (by simpa using hy)⟩
  have hEq : sSup (-S) = -sInf S := hneg_lub.csSup_eq hneg_ne
  linarith

/-- Theorem 2.7 (Archimedean Property): $\mathbb{N}$ is not bounded above in $\mathbb{R}$. -/
theorem archimedean_nat_unbounded : ¬ BddAbove (range ((↑) : ℕ → ℝ)) := by
  rintro ⟨M, hM⟩
  have hne : (range ((↑) : ℕ → ℝ)).Nonempty := ⟨(0 : ℕ), 0, rfl⟩
  obtain ⟨α, hα⟩ := lubp hne ⟨M, hM⟩
  obtain ⟨_, ⟨n, rfl⟩, hy⟩ := (isLUB_iff_eps hne hα.1).mp hα 1 one_pos
  have hle : ((n + 1 : ℕ) : ℝ) ≤ α := hα.1 ⟨n + 1, rfl⟩
  push_cast at hle
  linarith

/-- Theorem 2.8(a): for every $x \in \mathbb{R}$, there is $n \in \mathbb{N}$ with $n > x$. -/
theorem archimedean_exists_nat_gt (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := by
  by_contra! h
  exact archimedean_nat_unbounded ⟨x, by rintro _ ⟨n, rfl⟩; exact h n⟩

/-- Theorem 2.8(b): if $x > 0$ and $y \in \mathbb{R}$, there is $n \in \mathbb{N}$ with
$n x > y$. -/
theorem archimedean_exists_nat_mul_gt {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ n : ℕ, y < (n : ℝ) * x := by
  obtain ⟨n, hn⟩ := archimedean_exists_nat_gt (y / x)
  exact ⟨n, (div_lt_iff₀ hx).mp hn⟩

/-- Theorem 2.8(c): for every $\varepsilon > 0$, there is $N \in \mathbb{N}$ ($N \ge 1$) with
$1/N < \varepsilon$. -/
theorem archimedean_exists_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) < ε := by
  obtain ⟨n, hn⟩ := archimedean_exists_nat_gt (1 / ε)
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  rw [div_lt_iff₀ hN]
  have h1 : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  push_cast
  nlinarith

/-- Theorem 2.9 ($\sqrt{2}$ exists): there is a unique $\alpha > 0$ with $\alpha^2 = 2$. -/
theorem exists_unique_sqrt_two : ∃! α : ℝ, 0 < α ∧ α ^ 2 = 2 := by
  refine ⟨√2, ⟨by positivity, sq_sqrt (by norm_num)⟩, ?_⟩
  rintro β ⟨hβ, hsq⟩
  have h1 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Theorem 2.9 (Remark): for every $a > 0$, there is a unique $\alpha > 0$ with
$\alpha^2 = a$. -/
theorem exists_unique_sqrt {a : ℝ} (ha : 0 < a) : ∃! α : ℝ, 0 < α ∧ α ^ 2 = a := by
  refine ⟨√a, ⟨Real.sqrt_pos.mpr ha, sq_sqrt ha.le⟩, ?_⟩
  rintro β ⟨hβ, hsq⟩
  have h1 : √a ^ 2 = a := sq_sqrt ha.le
  nlinarith [Real.sqrt_pos.mpr ha]

/-- Theorem 2.10 (Density of $\mathbb{Q}$): if $x < y$ are real, there is $r \in \mathbb{Q}$
with $x < r < y$. -/
theorem dense_rat {x y : ℝ} (h : x < y) :
    ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < y :=
  exists_rat_btwn h

/-- Theorem 2.11(a): there are infinitely many rationals between any $x < y$. -/
theorem infinitely_many_rat_between {x y : ℝ} (h : x < y) :
    {r : ℚ | x < (r : ℝ) ∧ (r : ℝ) < y}.Infinite := by
  intro hfin
  obtain ⟨r₀, hr₀⟩ := dense_rat h
  have hne : hfin.toFinset.Nonempty := ⟨r₀, hfin.mem_toFinset.mpr hr₀⟩
  set m := hfin.toFinset.max' hne
  have hm : x < (m : ℝ) ∧ (m : ℝ) < y := hfin.mem_toFinset.mp (Finset.max'_mem _ hne)
  obtain ⟨r, hr1, hr2⟩ := dense_rat hm.2
  have hrm : r ≤ m := Finset.le_max' _ r (hfin.mem_toFinset.mpr ⟨hm.1.trans hr1, hr2⟩)
  have hlt : m < r := by exact_mod_cast hr1
  exact not_lt.mpr hrm hlt

/-- Theorem 2.11(b) (Density of irrationals): if $x < y$ are real, there is $w \notin \mathbb{Q}$
with $x < w < y$. -/
theorem dense_irrat {x y : ℝ} (h : x < y) :
    ∃ w : ℝ, Irrational w ∧ x < w ∧ w < y :=
  exists_irrational_btwn h

/-! ## Chapter 3: Sequences -/

/-- Definition 3.4 (Bounded sequence): $(a_n)$ is bounded if $\exists B > 0$ with $|a_n| \le B$
for all $n$. -/
def IsBoundedSeq (a : ℕ → ℝ) : Prop :=
  ∃ B > 0, ∀ n : ℕ, |a n| ≤ B

/-- Theorem 3.2 (Uniqueness of limits): if $a_n \to L_1$ and $a_n \to L_2$, then $L_1 = L_2$. -/
theorem seq_limit_unique {a : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : Tendsto a atTop (𝓝 L₁)) (h₂ : Tendsto a atTop (𝓝 L₂)) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Theorem 3.5 (Convergent $\Rightarrow$ bounded): every convergent sequence is bounded. -/
theorem convergent_isBoundedSeq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    IsBoundedSeq a := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 one_pos
  let S : Finset ℝ := insert (|L| + 1) ((Finset.range N).image (fun n => |a n|))
  refine ⟨S.max' (Finset.insert_nonempty _ _), ?_, fun n => ?_⟩
  · exact lt_of_lt_of_le (by positivity) (Finset.le_max' S _ (Finset.mem_insert_self _ _))
  · by_cases hn : N ≤ n
    · have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have h2 : |a n| ≤ |L| + 1 := by linarith [abs_sub_abs_le_abs_sub (a n) L]
      exact h2.trans (Finset.le_max' S _ (Finset.mem_insert_self _ _))
    · exact Finset.le_max' S _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))

/-- Theorem 3.7(1a) (Limit law, scalar multiple): if $a_n \to L$, then $c a_n \to c L$. -/
theorem seq_limit_const_mul {a : ℕ → ℝ} {L : ℝ} (c : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n ↦ c * a n) atTop (𝓝 (c * L)) :=
  ha.const_mul c

/-- Theorem 3.7(1b) (Limit law, sum): if $a_n \to L$ and $b_n \to M$, then
$a_n + b_n \to L + M$. -/
theorem seq_limit_add {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n ↦ a n + b n) atTop (𝓝 (L + M)) :=
  ha.add hb

/-- Theorem 3.7(1c) (Limit law, difference): if $a_n \to L$ and $b_n \to M$, then
$a_n - b_n \to L - M$. -/
theorem seq_limit_sub {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n ↦ a n - b n) atTop (𝓝 (L - M)) :=
  ha.sub hb

/-- Theorem 3.7(2) (Limit law, product): if $a_n \to L$ and $b_n \to M$, then
$a_n b_n \to L M$. -/
theorem seq_limit_mul {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n ↦ a n * b n) atTop (𝓝 (L * M)) :=
  ha.mul hb

/-- Theorem 3.7(3) (Limit law, quotient): if $a_n \to L$, $b_n \to M \ne 0$, and $b_n \ne 0$,
then $a_n / b_n \to L / M$. -/
theorem seq_limit_div {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M))
    (hM : M ≠ 0) (hb0 : ∀ n, b n ≠ 0) :
    Tendsto (fun n ↦ a n / b n) atTop (𝓝 (L / M)) := by
  have _ := hb0
  exact ha.div hb hM

/-- Theorem 3.7(4a) (Limit law, $k$-th root): if $a_n \to L$, $a_n \ge 0$, and $k \ge 1$, then
$a_n^{1/k} \to L^{1/k}$. -/
theorem seq_limit_root {a : ℕ → ℝ} {L : ℝ} {k : ℕ}
    (ha : Tendsto a atTop (𝓝 L)) (hnn : ∀ n, 0 ≤ a n) (hk : 0 < k) :
    Tendsto (fun n ↦ (a n) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 (L ^ ((1 : ℝ) / (k : ℝ)))) := by
  have _ := hnn
  have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  exact (Real.continuousAt_rpow_const L _ (Or.inr hpos.le)).tendsto.comp ha

/-- Theorem 3.7(4b) (Limit law, tail shift): if $a_n \to L$, then $a_{n+k} \to L$ for every
fixed $k \in \mathbb{N}$. -/
theorem seq_limit_shift {a : ℕ → ℝ} {L : ℝ} (k : ℕ)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n ↦ a (n + k)) atTop (𝓝 L) :=
  ha.comp (tendsto_add_atTop_nat k)

/-- Theorem 3.7 (Infinite product law): if $a_n \to +\infty$ and $b_n \to M > 0$, then
$a_n b_n \to +\infty$. -/
theorem seq_limit_atTop_mul_pos {a b : ℕ → ℝ} {M : ℝ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop (𝓝 M)) (hM : 0 < M) :
    Tendsto (fun n ↦ a n * b n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  have hb' : ∀ᶠ n in atTop, M / 2 < b n := hb.eventually (Ioi_mem_nhds (half_lt_self hM))
  have ha' : ∀ᶠ n in atTop, max 0 (2 * B / M) ≤ a n := ha.eventually (Ici_mem_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha'.and hb')
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨han, hbn⟩ := hN n hn
  have h1 : 2 * B / M ≤ a n := le_trans (le_max_right _ _) han
  have h2 : 0 ≤ a n := le_trans (le_max_left _ _) han
  have h3 : a n * (M / 2) ≤ a n * b n := mul_le_mul_of_nonneg_left hbn.le h2
  have h4 : (2 * B / M) * (M / 2) = B := by field_simp
  nlinarith

/-- Theorem 3.8(i) (Order Limit Theorem): if $a_n \to L$ and $a_n \ge 0$ for all $n$, then
$L \ge 0$. -/
theorem order_limit_nonneg {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hnn : ∀ n, 0 ≤ a n) : 0 ≤ L :=
  ge_of_tendsto' ha hnn

/-- Theorem 3.8(ii) (Order Limit Theorem): if $a_n \to L$, $b_n \to M$, and $a_n \le b_n$ for
all $n$, then $L \le M$. -/
theorem order_limit_le {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M))
    (hle : ∀ n, a n ≤ b n) : L ≤ M :=
  le_of_tendsto_of_tendsto' ha hb hle

/-- Theorem 3.9 (Squeeze Theorem): if $a_n \le b_n \le c_n$ for all $n$ and $a_n \to L$,
$c_n \to L$, then $b_n \to L$. -/
theorem seq_squeeze {a b c : ℕ → ℝ} {L : ℝ}
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto b atTop (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hc hab hbc

/-- Theorem 3.11(a) (Monotone Convergence Theorem, MCT — increasing): if $(a_n)$ is increasing
and bounded above, then it converges to $\sup \{a_n : n \in \mathbb{N}\}$. -/
theorem mct_increasing {a : ℕ → ℝ} (hmono : Monotone a) (hbdd : BddAbove (range a)) :
    Tendsto a atTop (𝓝 (sSup (range a))) :=
  tendsto_atTop_ciSup hmono hbdd

/-- Theorem 3.11(b) (Monotone Convergence Theorem, MCT — decreasing): if $(a_n)$ is decreasing
and bounded below, then it converges to $\inf \{a_n : n \in \mathbb{N}\}$. -/
theorem mct_decreasing {a : ℕ → ℝ} (hanti : Antitone a) (hbdd : BddBelow (range a)) :
    Tendsto a atTop (𝓝 (sInf (range a))) :=
  tendsto_atTop_ciInf hanti hbdd

/-- Theorem 3.13(a): for a strictly increasing index sequence $n_k$, $n_k \ge k$ for all $k$. -/
theorem subseq_index_ge {φ : ℕ → ℕ} (hφ : StrictMono φ) (k : ℕ) : k ≤ φ k :=
  hφ.id_le k

/-- Theorem 3.13(b): if $a_n \to L$, then every subsequence $a_{n_k} \to L$. -/
theorem tendsto_subseq {a : ℕ → ℝ} {L : ℝ} {φ : ℕ → ℕ}
    (ha : Tendsto a atTop (𝓝 L)) (hφ : StrictMono φ) :
    Tendsto (a ∘ φ) atTop (𝓝 L) :=
  ha.comp hφ.tendsto_atTop

/-- Theorem 3.14 (Divergence criterion): if $(a_n)$ has two subsequences converging to different
limits, then $(a_n)$ diverges. -/
theorem divergence_criterion {a : ℕ → ℝ} {φ ψ : ℕ → ℕ} {L₁ L₂ : ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (h₁ : Tendsto (a ∘ φ) atTop (𝓝 L₁)) (h₂ : Tendsto (a ∘ ψ) atTop (𝓝 L₂))
    (hne : L₁ ≠ L₂) : ¬ ∃ L : ℝ, Tendsto a atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact hne ((tendsto_nhds_unique (tendsto_subseq hL hφ) h₁).symm.trans
    (tendsto_nhds_unique (tendsto_subseq hL hψ) h₂))

/-- Theorem 3.15 (Bolzano–Weierstrass, BW): every bounded sequence of real numbers has a
convergent subsequence. -/
theorem bolzano_weierstrass {a : ℕ → ℝ} (hbdd : IsBoundedSeq a) :
    ∃ (φ : ℕ → ℕ) (L : ℝ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L) := by
  obtain ⟨B, _, hB⟩ := hbdd
  have hmem : ∀ n, a n ∈ Icc (-B) B := fun n => abs_le.mp (hB n)
  obtain ⟨L, _, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  exact ⟨φ, L, hφ, hlim⟩

/-- Theorem 3.16 (Monotone subsequence lemma): every sequence has a monotone subsequence. -/
theorem monotone_subseq (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (a ∘ φ) ∨ Antitone (a ∘ φ)) := by
  by_cases hpeaks : ∀ N : ℕ, ∃ n ≥ N, ∀ m ≥ n, a m ≤ a n
  · choose f hf_ge hf_peak using hpeaks
    let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_succ_le (hf_ge (φ k + 1))
    have hφ_peak : ∀ k, ∀ m ≥ φ k, a m ≤ a (φ k) := by
      intro k
      cases k with
      | zero => exact hf_peak 0
      | succ k => exact hf_peak (φ k + 1)
    refine ⟨φ, hφ_mono, Or.inr ?_⟩
    intro i j hij
    exact hφ_peak i (φ j) (hφ_mono.monotone hij)
  · push Not at hpeaks
    obtain ⟨N, hN⟩ := hpeaks
    have hnext : ∀ n ≥ N, ∃ m > n, a n < a m := by
      intro n hn
      obtain ⟨m, hmn, hlt⟩ := hN n hn
      have hne : m ≠ n := by rintro rfl; exact lt_irrefl _ hlt
      exact ⟨m, lt_of_le_of_ne hmn (Ne.symm hne), hlt⟩
    let step : {n : ℕ // N ≤ n} → {n : ℕ // N ≤ n} := fun x =>
      let h := hnext x.1 x.2
      ⟨h.choose, x.2.trans h.choose_spec.1.le⟩
    let seq : ℕ → {n : ℕ // N ≤ n} := Nat.rec ⟨N, le_rfl⟩ (fun _ x => step x)
    let φ : ℕ → ℕ := fun k => (seq k).1
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      (hnext (seq k).1 (seq k).2).choose_spec.1
    have ha_mono : Monotone (a ∘ φ) := monotone_nat_of_le_succ fun k =>
      (hnext (seq k).1 (seq k).2).choose_spec.2.le
    exact ⟨φ, hφ_mono, Or.inl ha_mono⟩

/-- Definition 3.17 (Tail supremum): $v_n = \sup \{a_k : k \ge n\}$. -/
def tailSup (a : ℕ → ℝ) (n : ℕ) : ℝ := sSup (a '' Ici n)

/-- Definition 3.17 (Tail infimum): $u_n = \inf \{a_k : k \ge n\}$. -/
def tailInf (a : ℕ → ℝ) (n : ℕ) : ℝ := sInf (a '' Ici n)

/-- Theorem 3.18(a): for a bounded sequence $(a_n)$, $\liminf a_n$ and $\limsup a_n$ both exist
and satisfy $\liminf a_n \le \limsup a_n$. -/
theorem liminf_le_limsup_exists {a : ℕ → ℝ} (hbdd : IsBoundedSeq a) :
    ∃ u v : ℝ, Tendsto (tailInf a) atTop (𝓝 u) ∧ Tendsto (tailSup a) atTop (𝓝 v) ∧
      u ≤ v := by
  obtain ⟨B, _, hB⟩ := hbdd
  have hne : ∀ n, (a '' Ici n).Nonempty := fun n => ⟨a n, n, mem_Ici.mpr le_rfl, rfl⟩
  have hbdd_above : ∀ n, BddAbove (a '' Ici n) := fun n =>
    ⟨B, by rintro _ ⟨k, _, rfl⟩; exact (abs_le.mp (hB k)).2⟩
  have hbdd_below : ∀ n, BddBelow (a '' Ici n) := fun n =>
    ⟨-B, by rintro _ ⟨k, _, rfl⟩; exact (abs_le.mp (hB k)).1⟩
  have hinf_mono : Monotone (tailInf a) := by
    intro m n hmn
    exact csInf_le_csInf (hbdd_below m) (hne n) (image_mono (Ici_subset_Ici.mpr hmn))
  have hsup_anti : Antitone (tailSup a) := by
    intro m n hmn
    exact csSup_le_csSup (hbdd_above m) (hne n) (image_mono (Ici_subset_Ici.mpr hmn))
  have hinf_le_a : ∀ n, tailInf a n ≤ a n := fun n =>
    csInf_le (hbdd_below n) ⟨n, mem_Ici.mpr le_rfl, rfl⟩
  have ha_le_sup : ∀ n, a n ≤ tailSup a n := fun n =>
    le_csSup (hbdd_above n) ⟨n, mem_Ici.mpr le_rfl, rfl⟩
  have hinf_bdd : BddAbove (range (tailInf a)) :=
    ⟨B, by rintro _ ⟨n, rfl⟩; exact (hinf_le_a n).trans (abs_le.mp (hB n)).2⟩
  have hsup_bdd : BddBelow (range (tailSup a)) :=
    ⟨-B, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hB n)).1.trans (ha_le_sup n)⟩
  have hu : Tendsto (tailInf a) atTop (𝓝 (sSup (range (tailInf a)))) :=
    mct_increasing hinf_mono hinf_bdd
  have hv : Tendsto (tailSup a) atTop (𝓝 (sInf (range (tailSup a)))) :=
    mct_decreasing hsup_anti hsup_bdd
  refine ⟨_, _, hu, hv, order_limit_le hu hv fun n => (hinf_le_a n).trans (ha_le_sup n)⟩

/-- Theorem 3.18(b): a bounded sequence $(a_n)$ converges to $L$ iff
$\liminf a_n = \limsup a_n = L$. -/
theorem tendsto_iff_liminf_eq_limsup {a : ℕ → ℝ} (hbdd : IsBoundedSeq a) (L : ℝ) :
    Tendsto a atTop (𝓝 L) ↔
      Tendsto (tailInf a) atTop (𝓝 L) ∧ Tendsto (tailSup a) atTop (𝓝 L) := by
  obtain ⟨B, _, hB⟩ := hbdd
  have hne : ∀ n, (a '' Ici n).Nonempty := fun n => ⟨a n, n, mem_Ici.mpr le_rfl, rfl⟩
  have hbdd_above : ∀ n, BddAbove (a '' Ici n) := fun n =>
    ⟨B, by rintro _ ⟨k, _, rfl⟩; exact (abs_le.mp (hB k)).2⟩
  have hbdd_below : ∀ n, BddBelow (a '' Ici n) := fun n =>
    ⟨-B, by rintro _ ⟨k, _, rfl⟩; exact (abs_le.mp (hB k)).1⟩
  have hinf_le_a : ∀ n, tailInf a n ≤ a n := fun n =>
    csInf_le (hbdd_below n) ⟨n, mem_Ici.mpr le_rfl, rfl⟩
  have ha_le_sup : ∀ n, a n ≤ tailSup a n := fun n =>
    le_csSup (hbdd_above n) ⟨n, mem_Ici.mpr le_rfl, rfl⟩
  constructor
  · intro ha
    constructor
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hlo : L - ε / 2 ≤ tailInf a n := by
        apply le_csInf (hne n)
        rintro _ ⟨k, hk, rfl⟩
        have h1 := hN k (hn.trans hk)
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      have hhi : tailInf a n ≤ L + ε / 2 := by
        have h1 := hN n hn
        rw [Real.dist_eq] at h1
        linarith [hinf_le_a n, (abs_lt.mp h1).2]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hlo : L - ε / 2 ≤ tailSup a n := by
        have h1 := hN n hn
        rw [Real.dist_eq] at h1
        linarith [ha_le_sup n, (abs_lt.mp h1).1]
      have hhi : tailSup a n ≤ L + ε / 2 := by
        apply csSup_le (hne n)
        rintro _ ⟨k, hk, rfl⟩
        have h1 := hN k (hn.trans hk)
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rintro ⟨hu, hv⟩
    exact seq_squeeze hinf_le_a ha_le_sup hu hv

/-- Theorem 3.20 (Convergent $\Rightarrow$ Cauchy): if $a_n \to L$, then $(a_n)$ is Cauchy. -/
theorem convergent_cauchySeq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    CauchySeq a :=
  h.cauchySeq

/-- Section 3.6 (Cauchy completeness / Midterm Q7a): every Cauchy sequence in $\mathbb{R}$
converges. -/
theorem cauchySeq_convergent {a : ℕ → ℝ} (h : CauchySeq a) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) :=
  cauchySeq_tendsto_of_complete h

/-- Section 3.6 (Cauchy criterion): a real sequence converges iff it is Cauchy. -/
theorem cauchy_criterion (a : ℕ → ℝ) :
    (∃ L : ℝ, Tendsto a atTop (𝓝 L)) ↔ CauchySeq a :=
  ⟨fun ⟨_, h⟩ => h.cauchySeq, cauchySeq_tendsto_of_complete⟩

/-! ## Chapter 4: Functions and limits of functions -/

/-- Theorem 4.4 (Sequential characterization of function limits, SC):
$\lim_{x \to a} f(x) = L \iff$ for every sequence $(x_n)$ with $x_n \ne a$ and $x_n \to a$,
$f(x_n) \to L$. -/
theorem limit_iff_sequential {f : ℝ → ℝ} {a L : ℝ} :
    Tendsto f (𝓝[≠] a) (𝓝 L) ↔
      ∀ x : ℕ → ℝ, (∀ n, x n ≠ a) → Tendsto x atTop (𝓝 a) →
        Tendsto (f ∘ x) atTop (𝓝 L) := by
  constructor
  · intro hf x hne hx
    exact hf.comp (tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall hne⟩)
  · intro hseq
    rw [Metric.tendsto_nhdsWithin_nhds]
    by_contra! h
    obtain ⟨ε, hε, hbad⟩ := h
    have hchoose : ∀ n : ℕ, ∃ y : ℝ, y ≠ a ∧ dist y a < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (f y) L := by
      intro n
      obtain ⟨y, hyne, hydist, hfy⟩ := hbad (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨y, hyne, hydist, hfy⟩
    choose x hxne hxdist hxf using hchoose
    have hx_lim : Tendsto x atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => (hxdist n).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    have hfx_lim := hseq x hxne hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hfx_lim ε hε
    have h1 := hN N le_rfl
    simp only [Function.comp_def] at h1
    linarith [h1, hxf N]

/-- Theorem 4.5 (Uniqueness of function limits): a function has at most one limit at $a$. -/
theorem fun_limit_unique {f : ℝ → ℝ} {a L₁ L₂ : ℝ}
    (h₁ : Tendsto f (𝓝[≠] a) (𝓝 L₁)) (h₂ : Tendsto f (𝓝[≠] a) (𝓝 L₂)) :
    L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Theorem 4.6 (Functions equal near $a$): if $f(x) = g(x)$ for all $x \ne a$ in an open
interval around $a$ and $\lim_{x \to a} f = L$, then $\lim_{x \to a} g = L$. -/
theorem limit_congr_near {f g : ℝ → ℝ} {a L : ℝ}
    (heq : ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f x = g x)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    Tendsto g (𝓝[≠] a) (𝓝 L) := by
  obtain ⟨δ, hδ, hfg⟩ := heq
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)]
    with x hxne hxball
  rw [Metric.mem_ball, Real.dist_eq] at hxball
  exact hfg x (abs_pos.mpr (sub_ne_zero.mpr hxne)) hxball

/-- Theorem 4.7(a) (Function limit law, sum): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M$, then $\lim_{x \to a} (f + g) = L + M$. -/
theorem fun_limit_add {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x ↦ f x + g x) (𝓝[≠] a) (𝓝 (L + M)) :=
  hf.add hg

/-- Theorem 4.7(b) (Function limit law, difference): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M$, then $\lim_{x \to a} (f - g) = L - M$. -/
theorem fun_limit_sub {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x ↦ f x - g x) (𝓝[≠] a) (𝓝 (L - M)) :=
  hf.sub hg

/-- Theorem 4.7(c) (Function limit law, scalar multiple): if $\lim_{x \to a} f = L$, then
$\lim_{x \to a} c f = c L$. -/
theorem fun_limit_const_mul {f : ℝ → ℝ} {a L : ℝ} (c : ℝ)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun x ↦ c * f x) (𝓝[≠] a) (𝓝 (c * L)) :=
  hf.const_mul c

/-- Theorem 4.7(d) (Function limit law, product): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M$, then $\lim_{x \to a} f g = L M$. -/
theorem fun_limit_mul {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x ↦ f x * g x) (𝓝[≠] a) (𝓝 (L * M)) :=
  hf.mul hg

/-- Theorem 4.7(e) (Function limit law, quotient): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M \ne 0$, then $\lim_{x \to a} f / g = L / M$. -/
theorem fun_limit_div {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) (hM : M ≠ 0) :
    Tendsto (fun x ↦ f x / g x) (𝓝[≠] a) (𝓝 (L / M)) :=
  hf.div hg hM

/-- Theorem 4.7(f) (Squeeze Theorem for functions): if $f \le g \le h$ near $a$ ($x \ne a$)
and $f, h \to L$ as $x \to a$, then $g \to L$ as $x \to a$. -/
theorem fun_squeeze {f g h : ℝ → ℝ} {a L : ℝ}
    (hbound : ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f x ≤ g x ∧ g x ≤ h x)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hh : Tendsto h (𝓝[≠] a) (𝓝 L)) :
    Tendsto g (𝓝[≠] a) (𝓝 L) := by
  obtain ⟨δ, hδ, hle⟩ := hbound
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)]
      with x hxne hxball
    rw [Metric.mem_ball, Real.dist_eq] at hxball
    exact (hle x (abs_pos.mpr (sub_ne_zero.mpr hxne)) hxball).1
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hδ)]
      with x hxne hxball
    rw [Metric.mem_ball, Real.dist_eq] at hxball
    exact (hle x (abs_pos.mpr (sub_ne_zero.mpr hxne)) hxball).2

/-- Theorem 4.9 (Two-sided vs. one-sided limits):
$\lim_{x \to a} f = L \iff \lim_{x \to a^+} f = L \text{ and } \lim_{x \to a^-} f = L$. -/
theorem limit_iff_one_sided {f : ℝ → ℝ} {a L : ℝ} :
    Tendsto f (𝓝[≠] a) (𝓝 L) ↔
      Tendsto f (𝓝[>] a) (𝓝 L) ∧ Tendsto f (𝓝[<] a) (𝓝 L) := by
  have hset : Ioi a ∪ Iio a = ({a}ᶜ : Set ℝ) := by
    ext x
    simp only [mem_union, mem_Ioi, mem_Iio, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩
  have hEq : (𝓝[≠] a : Filter ℝ) = 𝓝[>] a ⊔ 𝓝[<] a := by
    rw [← nhdsWithin_union, hset]
  rw [hEq, tendsto_sup]

/-- Theorem 4.10(a) (Fundamental trig limit): $\lim_{\theta \to 0} \frac{\sin \theta}{\theta}
= 1$. -/
theorem tendsto_sin_div_zero :
    Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
  simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero] at h
  refine h.congr fun θ => ?_
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Theorem 4.10(b) (Fundamental trig limit): $\lim_{\theta \to 0} \cos \theta = 1$. -/
theorem tendsto_cos_zero :
    Tendsto (fun θ : ℝ ↦ Real.cos θ) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto Real.cos (𝓝 0) (𝓝 1) := by
    simpa [Real.cos_zero] using (Real.continuous_cos.continuousAt (x := 0)).tendsto
  exact h.mono_left nhdsWithin_le_nhds

/-- Theorem 4.10(c) (Fundamental trig limit):
$\lim_{\theta \to 0} \frac{1 - \cos \theta}{\theta} = 0$. -/
theorem tendsto_one_sub_cos_div_zero :
    Tendsto (fun θ : ℝ ↦ (1 - Real.cos θ) / θ) (𝓝[≠] 0) (𝓝 0) := by
  have h := (Real.hasDerivAt_cos 0).tendsto_slope_zero.neg
  simp only [zero_add, Real.cos_zero, Real.sin_zero, neg_zero] at h
  refine h.congr fun θ => ?_
  simp only [smul_eq_mul]
  ring

/-- Theorem 4.12 (Logs grow slowly): $\lim_{x \to \infty} \frac{\ln x}{x} = 0$. -/
theorem tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero

/-! ## Chapter 5: Continuity -/

/-- Theorem 5.2 (Sequential continuity): $f$ is continuous at $a \iff$ for every sequence
$x_n \to a$, $f(x_n) \to f(a)$. -/
theorem continuousAt_iff_sequential {f : ℝ → ℝ} {a : ℝ} :
    ContinuousAt f a ↔
      ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 (f a)) := by
  constructor
  · intro hf x hx
    exact hf.tendsto.comp hx
  · intro hseq
    rw [Metric.continuousAt_iff]
    by_contra! h
    obtain ⟨ε, hε, hbad⟩ := h
    have hchoose : ∀ n : ℕ, ∃ y : ℝ, dist y a < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (f y) (f a) :=
      fun n => hbad (1 / (n + 1 : ℝ)) (by positivity)
    choose x hxdist hxf using hchoose
    have hx_lim : Tendsto x atTop (𝓝 a) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => (hxdist n).trans_le ?_⟩
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq x hx_lim) ε hε
    have h1 := hN N le_rfl
    simp only [Function.comp_def] at h1
    linarith [h1, hxf N]

/-- Theorem 5.4 (Definition of Thomae's function): $T(0) = 1$, $T(p/q) = 1/q$ for $p/q$ in
lowest terms with $q \in \mathbb{N}$, and $T(x) = 0$ for $x \notin \mathbb{Q}$. -/
def thomae (x : ℝ) : ℝ :=
  open Classical in
  if h : ∃ q : ℚ, (q : ℝ) = x then
    (1 : ℝ) / (h.choose.den : ℝ)
  else
    0

private lemma thomae_rat (q : ℚ) : thomae (q : ℝ) = (1 : ℝ) / (q.den : ℝ) := by
  unfold thomae
  split_ifs with h
  · rw [Rat.cast_injective h.choose_spec]
  · exact absurd ⟨q, rfl⟩ h

private lemma thomae_irrat {x : ℝ} (hx : Irrational x) : thomae x = 0 := by
  unfold thomae
  split_ifs with h
  · exact absurd ⟨h.choose, h.choose_spec⟩ hx
  · rfl

/-- Theorem 5.4(a) (Thomae's function): $T$ is discontinuous at every rational. -/
theorem thomae_not_continuousAt_rat (q : ℚ) :
    ¬ ContinuousAt thomae (q : ℝ) := by
  intro hcont
  have hpos : (0 : ℝ) < 1 / (q.den : ℝ) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / (q.den : ℝ)) hpos
  obtain ⟨w, hw_irrat, hqw, hwlt⟩ := exists_irrational_btwn (show (q : ℝ) < (q : ℝ) + δ by linarith)
  have hdist : dist w (q : ℝ) < δ := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  have h1 := hball hdist
  rw [thomae_irrat hw_irrat, thomae_rat q, Real.dist_eq, zero_sub, abs_neg,
    abs_of_pos hpos] at h1
  exact lt_irrefl _ h1

/-- Theorem 5.4(b) (Thomae's function): $T$ is continuous at every irrational. -/
theorem thomae_continuousAt_irrat {x : ℝ} (hx : Irrational x) :
    ContinuousAt thomae x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let M : ℕ := ⌈|x| + 1⌉₊
  let bound : ℤ := (M * N : ℕ)
  let F : Finset ℝ :=
    (Finset.Icc (-bound) bound ×ˢ Finset.Icc 1 N).image
      (fun pq : ℤ × ℕ => (pq.1 : ℝ) / (pq.2 : ℝ))
  let D : Finset ℝ := insert 1 (F.image (fun r => |r - x|))
  let δ : ℝ := D.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact one_pos
    · obtain ⟨r, hrF, rfl⟩ := Finset.mem_image.mp hd'
      obtain ⟨⟨p, q⟩, _, rfl⟩ := Finset.mem_image.mp hrF
      have hne : (p : ℝ) / (q : ℝ) ≠ x := by
        intro heq
        exact hx ⟨(p : ℚ) / (q : ℚ), by push_cast; exact heq⟩
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hδ_le_one : δ ≤ 1 := Finset.min'_le D 1 (Finset.mem_insert_self _ _)
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  rw [thomae_irrat hx, Real.dist_eq, sub_zero]
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = y
  · obtain ⟨q, rfl⟩ := hrat
    rw [thomae_rat q, abs_of_pos (by positivity)]
    have hgt : N < q.den := by
      by_contra! hle
      have hq_dist : |(q : ℝ) - x| < 1 := by
        rw [Real.dist_eq] at hy
        linarith
      have hq_abs : |(q : ℝ)| ≤ (M : ℝ) := by
        have h1 : |(q : ℝ)| ≤ |x| + 1 := by linarith [abs_sub_abs_le_abs_sub (q : ℝ) x]
        exact h1.trans (Nat.le_ceil _)
      have hnum_abs : |(q.num : ℝ)| ≤ (bound : ℝ) := by
        have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
          exact_mod_cast (Rat.num_div_den q).symm
        have hden_pos : (0 : ℝ) < (q.den : ℝ) := by positivity
        have h1 : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
          rw [hcast, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ hden_pos.ne']
        have h2 : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle
        rw [h1]
        have : |(q : ℝ)| * (q.den : ℝ) ≤ (M : ℝ) * (N : ℝ) :=
          mul_le_mul hq_abs h2 (by positivity) (by positivity)
        simpa [bound] using this
      have hnum_int : -bound ≤ q.num ∧ q.num ≤ bound := by
        have h1 := abs_le.mp hnum_abs
        exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
      have hq_mem_F : (q : ℝ) ∈ F := by
        refine Finset.mem_image.mpr ⟨(q.num, q.den), ?_, ?_⟩
        · exact Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr hnum_int, Finset.mem_Icc.mpr ⟨q.pos, hle⟩⟩
        · exact_mod_cast Rat.num_div_den q
      have hle_dist : δ ≤ |(q : ℝ) - x| :=
        Finset.min'_le D _
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(q : ℝ), hq_mem_F, rfl⟩))
      rw [Real.dist_eq] at hy
      linarith
    have hge : ((N : ℝ) + 1) ≤ (q.den : ℝ) := by exact_mod_cast hgt
    exact (one_div_le_one_div_of_le (by positivity) hge).trans_lt hN
  · have hy_irrat : Irrational y := fun ⟨q, hq⟩ => hrat ⟨q, hq⟩
    rw [thomae_irrat hy_irrat, abs_zero]
    exact hε

/-- Theorem 5.5(a) (Continuity of sum): if $f, g$ are continuous at $a$, so is $f + g$. -/
theorem continuousAt_add_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x ↦ f x + g x) a :=
  hf.add hg

/-- Theorem 5.5(b) (Continuity of difference): if $f, g$ are continuous at $a$, so is
$f - g$. -/
theorem continuousAt_sub_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x ↦ f x - g x) a :=
  hf.sub hg

/-- Theorem 5.5(c) (Continuity of scalar multiple): if $f$ is continuous at $a$, so is
$c f$. -/
theorem continuousAt_const_mul_real {f : ℝ → ℝ} {a : ℝ} (c : ℝ)
    (hf : ContinuousAt f a) :
    ContinuousAt (fun x ↦ c * f x) a :=
  hf.const_mul c

/-- Theorem 5.5(d) (Continuity of product): if $f, g$ are continuous at $a$, so is $f g$. -/
theorem continuousAt_mul_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x ↦ f x * g x) a :=
  hf.mul hg

/-- Theorem 5.5(e) (Continuity of quotient): if $f, g$ are continuous at $a$ and $g(a) \ne 0$,
then $f / g$ is continuous at $a$. -/
theorem continuousAt_div_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hga : g a ≠ 0) :
    ContinuousAt (fun x ↦ f x / g x) a :=
  hf.div hg hga

/-- Theorem 5.5(f) (Continuity of composition): if $f$ is continuous at $a$ and $g$ is
continuous at $f(a)$, then $g \circ f$ is continuous at $a$. -/
theorem continuousAt_comp_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (g ∘ f) a :=
  hg.comp hf

/-- Definition 5.6 (Bounded function): $f$ is bounded on $E$ if $\exists B > 0$ with
$|f(x)| \le B$ for all $x \in E$. -/
def IsBoundedOn (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∃ B > 0, ∀ x ∈ E, |f x| ≤ B

/-- Theorem 5.7(i) (Extreme Value Theorem, EVT — boundedness): if $f$ is continuous on $[a, b]$,
then $f$ is bounded on $[a, b]$. -/
theorem evt_bounded {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsBoundedOn f (Icc a b) := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨c, _, hc⟩ := isCompact_Icc.exists_isMaxOn hne hf.abs
  refine ⟨|f c| + 1, by positivity, fun x hx => ?_⟩
  have hle : |f x| ≤ |f c| := hc hx
  linarith

/-- Theorem 5.7(ii) (Extreme Value Theorem, EVT — attainment): if $f$ is continuous on $[a, b]$
($a \le b$), then there exist $c, d \in [a, b]$ with $f(d) \le f(x) \le f(c)$ for all
$x \in [a, b]$. -/
theorem evt_attains {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc a b, ∀ x ∈ Icc a b, f d ≤ f x ∧ f x ≤ f c := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hf
  obtain ⟨d, hd, hmin⟩ := isCompact_Icc.exists_isMinOn hne hf
  exact ⟨c, hc, d, hd, fun x hx => ⟨hmin hx, hmax hx⟩⟩

/-- Theorem 5.8 (Intermediate Value Theorem, IVT): if $f$ is continuous on $[a, b]$ and $L$
lies strictly between $f(a)$ and $f(b)$, then there exists $c \in (a, b)$ with $f(c) = L$. -/
theorem ivt {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hL : (f a < L ∧ L < f b) ∨ (f b < L ∧ L < f a)) :
    ∃ c ∈ Ioo a b, f c = L := by
  rcases hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hf ⟨h1.le, h2.le⟩
    refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hfc⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  · obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab hf ⟨h1.le, h2.le⟩
    refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hfc⟩
    · rintro rfl; linarith
    · rintro rfl; linarith

/-- Theorem 5.9 (Fixed Point Theorem): if $f : [a, b] \to [a, b]$ is continuous ($a \le b$),
then $f(p) = p$ for some $p \in [a, b]$. -/
theorem fixed_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    ∃ p ∈ Icc a b, f p = p := by
  have hga : 0 ≤ f a - a := sub_nonneg.mpr (hmaps ⟨le_rfl, hab⟩).1
  have hgb : f b - b ≤ 0 := sub_nonpos.mpr (hmaps ⟨hab, le_rfl⟩).2
  obtain ⟨p, hp, hgp⟩ :=
    intermediate_value_Icc' hab (hf.sub continuousOn_id) ⟨hgb, hga⟩
  exact ⟨p, hp, sub_eq_zero.mp hgp⟩

private lemma strictMonoOn_of_continuousOn_injOn_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) (hfab : f a < f b) :
    StrictMonoOn f (Icc a b) := by
  have hmid : ∀ z ∈ Ioo a b, f a < f z ∧ f z < f b := by
    intro z hz
    constructor
    · by_contra! hle
      have hne : f z ≠ f a := fun heq => hz.1.ne' (hinj ⟨hz.1.le, hz.2.le⟩ ⟨le_rfl, hab.le⟩ heq)
      have hlt : f z < f a := lt_of_le_of_ne hle hne
      obtain ⟨w, hw, hfw⟩ :=
        ivt hz.2.le (hf.mono (Icc_subset_Icc_left hz.1.le)) (Or.inl ⟨hlt, hfab⟩)
      have hw_mem : w ∈ Icc a b := ⟨hz.1.le.trans hw.1.le, hw.2.le⟩
      exact (hz.1.trans hw.1).ne' (hinj hw_mem ⟨le_rfl, hab.le⟩ hfw)
    · by_contra! hle
      have hne : f b ≠ f z := fun heq => hz.2.ne' (hinj ⟨hab.le, le_rfl⟩ ⟨hz.1.le, hz.2.le⟩ heq)
      have hlt : f b < f z := lt_of_le_of_ne hle hne
      obtain ⟨w, hw, hfw⟩ :=
        ivt hz.1.le (hf.mono (Icc_subset_Icc_right hz.2.le)) (Or.inl ⟨hfab, hlt⟩)
      have hw_mem : w ∈ Icc a b := ⟨hw.1.le, hw.2.le.trans hz.2.le⟩
      exact (hw.2.trans hz.2).ne (hinj hw_mem ⟨hab.le, le_rfl⟩ hfw)
  intro x hx y hy hxy
  by_cases hxa : x = a
  · subst hxa
    by_cases hyb : y = b
    · subst hyb; exact hfab
    · exact (hmid y ⟨hxy, lt_of_le_of_ne hy.2 hyb⟩).1
  · have hax : a < x := lt_of_le_of_ne hx.1 (Ne.symm hxa)
    by_cases hyb : y = b
    · subst hyb
      exact (hmid x ⟨hax, hxy⟩).2
    · have hyb' : y < b := lt_of_le_of_ne hy.2 hyb
      by_contra! hle
      have hne : f y ≠ f x := fun heq => hxy.ne' (hinj hy hx heq)
      have hlt : f y < f x := lt_of_le_of_ne hle hne
      have hfy_gt : f a < f y := (hmid y ⟨hax.trans hxy, hyb'⟩).1
      obtain ⟨w, hw, hfw⟩ := ivt hax.le (hf.mono (Icc_subset_Icc_right hx.2)) (Or.inl ⟨hfy_gt, hlt⟩)
      have hw_mem : w ∈ Icc a b := ⟨hw.1.le, hw.2.le.trans hx.2⟩
      exact (hw.2.trans hxy).ne (hinj hw_mem hy hfw)

/-- Theorem 5.10 (Continuous + injective $\Rightarrow$ strictly monotone): if $f$ is continuous
and injective on $[a, b]$, then $f$ is strictly increasing or strictly decreasing on $[a, b]$. -/
theorem continuousOn_injOn_strictMono_or_strictAnti {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := by
  by_cases hab : a < b
  · rcases lt_trichotomy (f a) (f b) with hlt | heq | hgt
    · exact Or.inl (strictMonoOn_of_continuousOn_injOn_lt hab hf hinj hlt)
    · exact absurd (hinj ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ heq) hab.ne
    · right
      have hneg_mono := strictMonoOn_of_continuousOn_injOn_lt hab hf.neg
        (fun x hx y hy h => hinj hx hy (neg_injective h)) (neg_lt_neg hgt)
      intro x hx y hy hxy
      exact neg_lt_neg_iff.mp (hneg_mono hx hy hxy)
  · left
    intro x hx y hy hxy
    linarith [hx.1, hy.2]

/-- Theorem 5.11 (Continuous inverse): if $f : [a, b] \to \mathbb{R}$ is continuous and
injective with inverse $g$ on $J = f([a, b])$, then $g$ is continuous on $J$, and strictly
increasing (resp. decreasing) if $f$ is. -/
theorem continuous_inverse {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b))
    (hinv : LeftInvOn g f (Icc a b)) :
    ContinuousOn g (f '' Icc a b) ∧
      (StrictMonoOn f (Icc a b) → StrictMonoOn g (f '' Icc a b)) ∧
      (StrictAntiOn f (Icc a b) → StrictAntiOn g (f '' Icc a b)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x₀, hx₀, rfl⟩
    rw [Metric.continuousWithinAt_iff]
    by_contra! h
    obtain ⟨ε, hε, hbad⟩ := h
    have hchoose : ∀ n : ℕ, ∃ x ∈ Icc a b,
        dist (f x) (f x₀) < 1 / (n + 1 : ℝ) ∧ ε ≤ dist (g (f x)) (g (f x₀)) := by
      intro n
      obtain ⟨y, ⟨x, hx, rfl⟩, hydist, hgdist⟩ := hbad (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨x, hx, hydist, hgdist⟩
    choose x hxmem hfxdist hgxdist using hchoose
    obtain ⟨x_star, hx_star, φ, hφ, hx_lim⟩ := isCompact_Icc.tendsto_subseq hxmem
    have hfx_lim1 : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f x_star)) :=
      (hf.continuousWithinAt hx_star).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, Eventually.of_forall fun k => hxmem (φ k)⟩)
    have hfx_lim2 : Tendsto (fun k => f (x (φ k))) atTop (𝓝 (f x₀)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun k hk => (hfxdist (φ k)).trans_le ?_⟩
      have hge : N ≤ φ k := hk.trans (hφ.id_le k)
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hge 1)).trans hN.le
    have hx_eq : x_star = x₀ := hinj hx_star hx₀ (tendsto_nhds_unique hfx_lim1 hfx_lim2)
    rw [hx_eq] at hx_lim
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx_lim ε hε
    have h1 := hgxdist (φ N)
    rw [hinv (hxmem (φ N)), hinv hx₀] at h1
    have h2 := hN N le_rfl
    simp only [Function.comp_def] at h2
    linarith
  · rintro hmono _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
    rw [hinv hx₁, hinv hx₂]
    rcases lt_trichotomy x₁ x₂ with h | rfl | h
    · exact h
    · exact absurd hlt (lt_irrefl _)
    · exact absurd (hmono hx₂ hx₁ h) (not_lt.mpr hlt.le)
  · rintro hanti _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hlt
    rw [hinv hx₁, hinv hx₂]
    rcases lt_trichotomy x₁ x₂ with h | rfl | h
    · exact absurd (hanti hx₁ hx₂ h) (not_lt.mpr hlt.le)
    · exact absurd hlt (lt_irrefl _)
    · exact h

/-- Theorem 5.13 (Heine–Cantor): if $f$ is continuous on $[a, b]$, then $f$ is uniformly
continuous on $[a, b]$. -/
theorem heine_cantor {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hf

/-! ## Chapter 6: Differentiation -/

/-- Theorem 6.2 (Differentiable $\Rightarrow$ continuous): if $f$ is differentiable at $a$, then
$f$ is continuous at $a$. -/
theorem differentiableAt_continuousAt_real {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) : ContinuousAt f a :=
  hf.continuousAt

/-- Theorem 6.3(a) (Linearity of the derivative): if $f, g$ are differentiable at $x$, then
$(\alpha f + \beta g)'(x) = \alpha f'(x) + \beta g'(x)$. -/
theorem deriv_linear_comb {f g : ℝ → ℝ} {α β x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ α * f t + β * g t) (α * deriv f x + β * deriv g x) x :=
  (hf.hasDerivAt.const_mul α).add (hg.hasDerivAt.const_mul β)

/-- Theorem 6.3(b) (Product rule): if $f, g$ are differentiable at $x$, then
$(f g)'(x) = f'(x) g(x) + f(x) g'(x)$. -/
theorem deriv_product_rule {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ f t * g t) (deriv f x * g x + f x * deriv g x) x :=
  hf.hasDerivAt.mul hg.hasDerivAt

/-- Theorem 6.3(c) (Quotient rule): if $f, g$ are differentiable at $x$ and $g(x) \ne 0$, then
$(f / g)'(x) = \frac{f'(x) g(x) - f(x) g'(x)}{g(x)^2}$. -/
theorem deriv_quotient_rule {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t)
      ((deriv f x * g x - f x * deriv g x) / (g x) ^ 2) x :=
  hf.hasDerivAt.div hg.hasDerivAt hgx

private lemma hasDerivAt_of_caratheodory {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : ContinuousAt φ c)
    (heq : ∃ δ > 0, ∀ x, |x - c| < δ → f x - f c = φ x * (x - c)) :
    HasDerivAt f (φ c) c := by
  obtain ⟨δ, hδ, hfg⟩ := heq
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hφ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hδ)]
    with x hxne hxball
  rw [Metric.mem_ball, Real.dist_eq] at hxball
  rw [slope_def_field, hfg x hxball, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxne)]

/-- Theorem 6.4(a) (Carathéodory characterization): $f$ is differentiable at $c \iff$ there is
a function $\varphi$, continuous at $c$, with $f(x) - f(c) = \varphi(x)(x - c)$ for all $x$
near $c$. -/
theorem caratheodory_iff {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAt ℝ f c ↔
      ∃ φ : ℝ → ℝ, ContinuousAt φ c ∧
        ∃ δ > 0, ∀ x, |x - c| < δ → f x - f c = φ x * (x - c) := by
  constructor
  · intro hf
    let φ : ℝ → ℝ := fun x => if x = c then deriv f c else (f x - f c) / (x - c)
    refine ⟨φ, ?_, 1, one_pos, fun x _ => ?_⟩
    · have hslope : Tendsto (slope f c) (𝓝[≠] c) (𝓝 (deriv f c)) :=
        hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
      refine ⟨δ, hδ, fun x hx => ?_⟩
      by_cases hxc : x = c
      · subst hxc; simpa using hε
      · have h1 := hball hxc hx
        simpa [φ, hxc, slope_def_field] using h1
    · by_cases hxc : x = c
      · simp [hxc]
      · simp only [φ]
        split_ifs
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hxc)]
  · rintro ⟨φ, hφ, heq⟩
    exact (hasDerivAt_of_caratheodory hφ heq).differentiableAt

/-- Theorem 6.4(b) (Carathéodory characterization — derivative value): in Theorem 6.4,
$\varphi(c) = f'(c)$. -/
theorem caratheodory_deriv {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : ContinuousAt φ c)
    (heq : ∃ δ > 0, ∀ x, |x - c| < δ → f x - f c = φ x * (x - c)) :
    HasDerivAt f (φ c) c :=
  hasDerivAt_of_caratheodory hφ heq

/-- Theorem 6.5 (Chain rule): if $f$ is differentiable at $x_0$ and $g$ is differentiable at
$f(x_0)$, then $(g \circ f)'(x_0) = g'(f(x_0)) f'(x_0)$. -/
theorem chain_rule {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g (f x₀)) :
    HasDerivAt (g ∘ f) (deriv g (f x₀) * deriv f x₀) x₀ :=
  hg.hasDerivAt.comp x₀ hf.hasDerivAt

/-- Theorem 6.6 (Derivative of the inverse): if $f : (a, b) \to (c, d)$ is continuous, strictly
monotone and onto with inverse $g$, and differentiable at $x_0 \in (a, b)$ with
$f'(x_0) \ne 0$, then $g$ is differentiable at $y_0 = f(x_0)$ with
$g'(y_0) = 1 / f'(x_0)$. -/
theorem deriv_inverse {f g : ℝ → ℝ} {a b c d x₀ : ℝ}
    (hab : a < b) (hcd : c < d) (hx₀ : x₀ ∈ Ioo a b)
    (hcont : ContinuousOn f (Ioo a b))
    (hmono : StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b))
    (hbij : BijOn f (Ioo a b) (Ioo c d))
    (hleft : LeftInvOn g f (Ioo a b)) (hright : RightInvOn g f (Ioo c d))
    (hdiff : DifferentiableAt ℝ f x₀) (hf' : deriv f x₀ ≠ 0) :
    HasDerivAt g (1 / deriv f x₀) (f x₀) := by
  have _ := hab
  have _ := hcd
  set u := (a + x₀) / 2 with hu_def
  set v := (x₀ + b) / 2 with hv_def
  have huv_sub : Icc u v ⊆ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1, hx₀.1, hu_def], by linarith [hx.2, hx₀.2, hv_def]⟩
  have hu_mem : u ∈ Ioo a b := huv_sub ⟨le_rfl, by linarith [hx₀.1, hx₀.2, hu_def, hv_def]⟩
  have hv_mem : v ∈ Ioo a b := huv_sub ⟨by linarith [hx₀.1, hx₀.2, hu_def, hv_def], le_rfl⟩
  have huv_le : u ≤ v := by linarith [hx₀.1, hx₀.2, hu_def, hv_def]
  have hux₀ : u < x₀ := by linarith [hx₀.1, hu_def]
  have hx₀v : x₀ < v := by linarith [hx₀.2, hv_def]
  have hg_contOn : ContinuousOn g (f '' Icc u v) :=
    (continuous_inverse (hcont.mono huv_sub) (hbij.injOn.mono huv_sub) (hleft.mono huv_sub)).1
  have hf_nhds : f '' Icc u v ∈ 𝓝 (f x₀) := by
    rcases hmono with hm | ha
    · have h1 : f u < f x₀ := hm hu_mem hx₀ hux₀
      have h2 : f x₀ < f v := hm hx₀ hv_mem hx₀v
      refine Filter.mem_of_superset (Ioo_mem_nhds h1 h2) ?_
      intro y hy
      exact intermediate_value_Icc huv_le (hcont.mono huv_sub) ⟨hy.1.le, hy.2.le⟩
    · have h1 : f v < f x₀ := ha hx₀ hv_mem hx₀v
      have h2 : f x₀ < f u := ha hu_mem hx₀ hux₀
      refine Filter.mem_of_superset (Ioo_mem_nhds h1 h2) ?_
      intro y hy
      exact intermediate_value_Icc' huv_le (hcont.mono huv_sub) ⟨hy.1.le, hy.2.le⟩
  have hg_cont : ContinuousAt g (f x₀) := hg_contOn.continuousAt hf_nhds
  have hgfx₀ : g (f x₀) = x₀ := hleft hx₀
  have hfx₀_mem : f x₀ ∈ Ioo c d := hbij.mapsTo hx₀
  have hg_tendsto : Tendsto g (𝓝[≠] (f x₀)) (𝓝[≠] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [hgfx₀] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hfx₀_mem.1 hfx₀_mem.2)] with y hyne hycd
    intro hgy
    rw [mem_singleton_iff] at hgy
    exact hyne (mem_singleton_iff.mpr (by rw [← hright hycd, hgy]))
  have hslope_f : Tendsto (fun x => (slope f x₀ x)⁻¹) (𝓝[≠] x₀) (𝓝 (1 / deriv f x₀)) := by
    simpa [one_div] using (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).inv₀ hf'
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hslope_f.comp hg_tendsto).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hfx₀_mem.1 hfx₀_mem.2)] with y hyne hycd
  simp only [Function.comp_def, slope_def_field, hright hycd, hgfx₀, inv_div]

/-- Theorem 6.8 (Fermat's Theorem): if $c \in (a, b)$ is a local extremum of $f$ and $f'(c)$
exists, then $f'(c) = 0$. -/
theorem fermat {f : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hextr : IsLocalExtr f c) (hdiff : DifferentiableAt ℝ f c) :
    deriv f c = 0 := by
  have _ := hc
  have _ := hdiff
  exact hextr.deriv_eq_zero

/-- Theorem 6.9 (Rolle's Theorem): if $f$ is continuous on $[a, b]$, differentiable on $(a, b)$,
and $f(a) = f(b)$, then $f'(c) = 0$ for some $c \in (a, b)$. -/
theorem rolle {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (heq : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 := by
  have _ := hdiff
  exact exists_deriv_eq_zero hab hcont heq

/-- Theorem 6.10 (Mean Value Theorem, MVT): if $f$ is continuous on $[a, b]$ and differentiable
on $(a, b)$, then $f'(c) = \frac{f(b) - f(a)}{b - a}$ for some $c \in (a, b)$. -/
theorem mvt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hcont hdiff

/-- Theorem 6.11(a) (Consequence of MVT — zero derivative): if $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and $f' = 0$ on $(a, b)$, then $f$ is constant on $[a, b]$. -/
theorem deriv_eq_zero_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hzero : ∀ x ∈ Ioo a b, deriv f x = 0) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, f x = C := by
  have _ := hab
  refine ⟨f a, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · obtain ⟨c, hc, hfc⟩ := mvt hax (hcont.mono (Icc_subset_Icc_right hx.2))
      (hdiff.mono (Ioo_subset_Ioo_right hx.2))
    have hc_ab : c ∈ Ioo a b := ⟨hc.1, hc.2.trans_le hx.2⟩
    rw [hzero c hc_ab, eq_comm, div_eq_zero_iff] at hfc
    rcases hfc with hsub | hxa
    · exact sub_eq_zero.mp hsub
    · exact absurd (sub_eq_zero.mp hxa) hax.ne'

/-- Theorem 6.11(b) (Consequence of MVT — equal derivatives): if $f, g$ are continuous on
$[a, b]$, differentiable on $(a, b)$, and $f' = g'$ on $(a, b)$, then $f = g + C$ on $[a, b]$
for a constant $C$. -/
theorem deriv_eq_const_diff {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (heq : ∀ x ∈ Ioo a b, deriv f x = deriv g x) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, f x = g x + C := by
  have hzero : ∀ x ∈ Ioo a b, deriv (fun t => f t - g t) x = 0 := by
    intro x hx
    have hfx := (hf_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    have hgx := (hg_diff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    change deriv (f - g) x = 0
    rw [(hfx.hasDerivAt.sub hgx.hasDerivAt).deriv, heq x hx, sub_self]
  obtain ⟨C, hC⟩ := deriv_eq_zero_const hab (hf_cont.sub hg_cont) (hf_diff.sub hg_diff) hzero
  exact ⟨C, fun x hx => eq_add_of_sub_eq' (hC x hx)⟩

/-- Theorem 6.11(c) (Consequence of MVT — exponential ODE): if $f' = f$ on $\mathbb{R}$, then
$f(x) = C e^x$ for a constant $C$. -/
theorem deriv_eq_self_exp {f : ℝ → ℝ}
    (hdiff : Differentiable ℝ f) (hode : ∀ x, deriv f x = f x) :
    ∃ C : ℝ, ∀ x, f x = C * Real.exp x := by
  let g : ℝ → ℝ := fun x => f x * Real.exp (-x)
  have hg_deriv : ∀ x, deriv g x = 0 := by
    intro x
    have hexp : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h := (hdiff x).hasDerivAt.mul hexp
    change deriv (f * fun t => Real.exp (-t)) x = 0
    rw [h.deriv, hode x]
    ring
  have hconst : ∀ x, g x = g 0 := fun x =>
    is_const_of_deriv_eq_zero
      (hdiff.mul (Real.differentiable_exp.comp differentiable_neg)) hg_deriv x 0
  refine ⟨f 0, fun x => ?_⟩
  have hx := hconst x
  simp only [g, neg_zero, Real.exp_zero, mul_one] at hx
  calc f x = f x * Real.exp (-x) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = f 0 * Real.exp x := by rw [hx]

/-- Theorem 6.12(a) (Increasing Function Theorem): if $f$ is continuous on $[a, b]$ and
differentiable on $(a, b)$, then $f$ is increasing on $[a, b] \iff f'(x) \ge 0$ for all
$x \in (a, b)$. -/
theorem monotoneOn_iff_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    MonotoneOn f (Icc a b) ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv f x := by
  constructor
  · intro hmono x hx
    have hdx : HasDerivAt f (deriv f x) x :=
      ((hdiff x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)).hasDerivAt
    have hlim : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdx).mono_left
        (nhdsWithin_mono x fun y hy => ne_of_gt hy)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hygt hyab
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono ⟨hx.1.le, hx.2.le⟩ ⟨hyab.1.le, hyab.2.le⟩ hygt.le))
      (sub_pos.mpr hygt).le
  · intro hnonneg x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc, hfc⟩ := mvt hlt (hcont.mono (Icc_subset_Icc hx.1 hy.2))
        (hdiff.mono (Ioo_subset_Ioo hx.1 hy.2))
      have hc_ab : c ∈ Ioo a b := ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩
      have h0 : 0 ≤ (f y - f x) / (y - x) := hfc ▸ hnonneg c hc_ab
      have hpos : 0 < y - x := sub_pos.mpr hlt
      linarith [(div_nonneg_iff.mp h0).resolve_right (fun h => by linarith)]

/-- Theorem 6.12(b) (Increasing Function Theorem — strict): if $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and $f'(x) > 0$ on $(a, b)$, then $f$ is strictly increasing on
$[a, b]$. -/
theorem strictMonoOn_of_deriv_pos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hlt
  obtain ⟨c, hc, hfc⟩ := mvt hlt (hcont.mono (Icc_subset_Icc hx.1 hy.2))
    (hdiff.mono (Ioo_subset_Ioo hx.1 hy.2))
  have hc_ab : c ∈ Ioo a b := ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩
  have h0 : 0 < (f y - f x) / (y - x) := hfc ▸ hpos c hc_ab
  have hyx : 0 < y - x := sub_pos.mpr hlt
  have hsub : 0 < f y - f x := (div_pos_iff_of_pos_right hyx).mp h0
  linarith

/-- Theorem 6.13(a) (First Derivative Test — local max): if $f$ is continuous on
$(c - \delta, c + \delta)$ and differentiable there except possibly at $c$, with $f' \ge 0$ on
$(c - \delta, c)$ and $f' \le 0$ on $(c, c + \delta)$, then $c$ is a local max. -/
theorem first_deriv_test_max {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Ioo (c - δ) (c + δ)))
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ) \ {c}))
    (hleft : ∀ x ∈ Ioo (c - δ) c, 0 ≤ deriv f x)
    (hright : ∀ x ∈ Ioo c (c + δ), deriv f x ≤ 0) :
    IsLocalMax f c := by
  refine Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : c - δ < c) (by linarith : c < c + δ))
    fun x hx => ?_
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hfξ⟩ := mvt hlt
      (hcont.mono fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt (by linarith)⟩)
      (hdiff.mono fun t ht => ⟨⟨hx.1.trans ht.1, ht.2.trans (by linarith)⟩, ht.2.ne⟩)
    have hξ_left : ξ ∈ Ioo (c - δ) c := ⟨hx.1.trans hξ.1, hξ.2⟩
    have h0 : 0 ≤ (f c - f x) / (c - x) := hfξ ▸ hleft ξ hξ_left
    have hpos : 0 < c - x := sub_pos.mpr hlt
    have hsub : 0 ≤ f c - f x := (div_nonneg_iff.mp h0).resolve_right (fun h => by linarith) |>.1
    linarith
  · exact le_rfl
  · obtain ⟨ξ, hξ, hfξ⟩ := mvt hgt
      (hcont.mono fun t ht => ⟨(by linarith : c - δ < c).trans_le ht.1, ht.2.trans_lt hx.2⟩)
      (hdiff.mono fun t ht => ⟨⟨(by linarith : c - δ < c).trans ht.1, ht.2.trans hx.2⟩, ht.1.ne'⟩)
    have hξ_right : ξ ∈ Ioo c (c + δ) := ⟨hξ.1, hξ.2.trans hx.2⟩
    have h0 : (f x - f c) / (x - c) ≤ 0 := hfξ ▸ hright ξ hξ_right
    have hpos : 0 < x - c := sub_pos.mpr hgt
    have hsub : f x - f c ≤ 0 := by
      by_contra! hgt'
      exact not_lt.mpr h0 (div_pos hgt' hpos)
    linarith

/-- Theorem 6.13(b) (First Derivative Test — local min): if $f$ is continuous on
$(c - \delta, c + \delta)$ and differentiable there except possibly at $c$, with $f' \le 0$ on
$(c - \delta, c)$ and $f' \ge 0$ on $(c, c + δ)$, then $c$ is a local min. -/
theorem first_deriv_test_min {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Ioo (c - δ) (c + δ)))
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ) \ {c}))
    (hleft : ∀ x ∈ Ioo (c - δ) c, deriv f x ≤ 0)
    (hright : ∀ x ∈ Ioo c (c + δ), 0 ≤ deriv f x) :
    IsLocalMin f c := by
  have hmax : IsLocalMax (fun t => -f t) c := by
    refine first_deriv_test_max hδ hcont.neg hdiff.neg (fun x hx => ?_) (fun x hx => ?_)
    · change 0 ≤ deriv (-f) x; rw [deriv.neg]; exact neg_nonneg.mpr (hleft x hx)
    · change deriv (-f) x ≤ 0; rw [deriv.neg]; exact neg_nonpos.mpr (hright x hx)
  exact hmax.mono fun x hx => neg_le_neg_iff.mp hx

/-- Theorem 6.14(a) (Second Derivative Test — local min): if $f'$ exists near $c$, $f''(c)$
exists, $f'(c) = 0$, and $f''(c) > 0$, then $c$ is a local min. -/
theorem second_deriv_test_min {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ)))
    (hdiff2 : DifferentiableAt ℝ (deriv f) c)
    (hcrit : deriv f c = 0) (hpos : 0 < deriv (deriv f) c) :
    IsLocalMin f c := by
  have hslope : Tendsto (slope (deriv f) c) (𝓝[≠] c) (𝓝 (deriv (deriv f) c)) :=
    hasDerivAt_iff_tendsto_slope.mp hdiff2.hasDerivAt
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope
    (deriv (deriv f) c) hpos
  set δ₂ := min δ δ₁
  have hδ₂ : 0 < δ₂ := lt_min hδ hδ₁
  have hsub : Ioo (c - δ₂) (c + δ₂) ⊆ Ioo (c - δ) (c + δ) :=
    Ioo_subset_Ioo (by linarith [min_le_left δ δ₁]) (by linarith [min_le_left δ δ₁])
  have hpos_slope : ∀ x, x ≠ c → |x - c| < δ₂ → 0 < deriv f x / (x - c) := by
    intro x hne hx
    have h1 := hball hne (by rw [Real.dist_eq]; exact hx.trans_le (min_le_right δ δ₁))
    rw [Real.dist_eq, slope_def_field, hcrit, sub_zero] at h1
    linarith [(abs_lt.mp h1).1]
  refine first_deriv_test_min hδ₂ (hdiff.continuousOn.mono hsub)
    (hdiff.mono (sdiff_subset.trans hsub)) (fun x hx => ?_) (fun x hx => ?_)
  · have h1 := hpos_slope x hx.2.ne (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hneg : x - c < 0 := sub_neg.mpr hx.2
    have hle : deriv f x < 0 := by
      by_contra! hge
      exact not_le.mpr h1 (div_nonpos_of_nonneg_of_nonpos hge hneg.le)
    exact hle.le
  · have h1 := hpos_slope x hx.1.ne' (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hgt : 0 < x - c := sub_pos.mpr hx.1
    exact ((div_pos_iff_of_pos_right hgt).mp h1).le

/-- Theorem 6.14(b) (Second Derivative Test — local max): if $f'$ exists near $c$, $f''(c)$
exists, $f'(c) = 0$, and $f''(c) < 0$, then $c$ is a local max. -/
theorem second_deriv_test_max {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ)))
    (hdiff2 : DifferentiableAt ℝ (deriv f) c)
    (hcrit : deriv f c = 0) (hneg : deriv (deriv f) c < 0) :
    IsLocalMax f c := by
  have hmin : IsLocalMin (fun t => -f t) c := by
    have hderiv_neg : deriv (fun t => -f t) = fun t => -deriv f t := by
      ext t; exact deriv.neg
    refine second_deriv_test_min hδ hdiff.neg ?_ ?_ ?_
    · rw [hderiv_neg]; exact hdiff2.neg
    · rw [hderiv_neg]; simp [hcrit]
    · rw [hderiv_neg]
      change 0 < deriv (-deriv f) c
      rw [deriv.neg]
      linarith
  exact hmin.mono fun x hx => neg_le_neg_iff.mp hx

/-- Theorem 6.16 (Slope criterion for convexity): on an interval $I$, $f$ is convex iff for all
$x < z < y$ in $I$, $\frac{f(z)-f(x)}{z-x} \le \frac{f(y)-f(x)}{y-x} \le
\frac{f(y)-f(z)}{y-z}$. -/
theorem convexOn_iff_slope {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) :
    ConvexOn ℝ I f ↔
      ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ I, x < z → z < y →
        (f z - f x) / (z - x) ≤ (f y - f x) / (y - x) ∧
        (f y - f x) / (y - x) ≤ (f y - f z) / (y - z) := by
  constructor
  · intro hf x hx z _ y hy hxz hzy
    have hxy : 0 < y - x := by linarith
    have hzx : 0 < z - x := by linarith
    have hyz : 0 < y - z := by linarith
    set a := (y - z) / (y - x)
    set b := (z - x) / (y - x)
    have ha : 0 ≤ a := div_nonneg hyz.le hxy.le
    have hb : 0 ≤ b := div_nonneg hzx.le hxy.le
    have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
    have hz_eq : a • x + b • y = z := by simp only [a, b, smul_eq_mul]; field_simp; ring
    have hconv := hf.2 hx hy ha hb hab
    rw [hz_eq] at hconv
    simp only [smul_eq_mul, a, b] at hconv
    have hmul : (y - x) * f z ≤ (y - z) * f x + (z - x) * f y := by
      have h1 := mul_le_mul_of_nonneg_left hconv hxy.le
      have h2 : (y - x) * ((y - z) / (y - x) * f x + (z - x) / (y - x) * f y) =
          (y - z) * f x + (z - x) * f y := by field_simp
      linarith
    constructor
    · rw [div_le_div_iff₀ hzx hxy]; nlinarith
    · rw [div_le_div_iff₀ hxy hyz]; nlinarith
  · intro hslope
    refine ⟨hI, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simp [hb1]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      simp [ha1]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · set z := a * x + b * y with hz_def
      have ha' : a = 1 - b := by linarith
      have hxz : x < z := by rw [hz_def, ha']; nlinarith [mul_pos hb_pos (sub_pos.mpr hxy)]
      have hzy : z < y := by rw [hz_def, ha']; nlinarith [mul_pos ha_pos (sub_pos.mpr hxy)]
      have hzI : z ∈ I := hI hx hy ha hb hab
      have h1 := (hslope x hx z hzI y hy hxz hzy).1
      rw [div_le_div_iff₀ (sub_pos.mpr hxz) (sub_pos.mpr hxy)] at h1
      have hzx : z - x = b * (y - x) := by rw [hz_def, ha']; ring
      rw [hzx] at h1
      have hpos : 0 < y - x := sub_pos.mpr hxy
      have h2 : f z - f x ≤ b * (f y - f x) := by nlinarith
      rw [ha']; linarith
    · have h1 : a * x + b * x = x := by linear_combination hab * x
      have h2 : a * f x + b * f x = f x := by linear_combination hab * f x
      rw [h1, h2]
    · set z := a * x + b * y with hz_def
      have hb' : b = 1 - a := by linarith
      have hyz : y < z := by rw [hz_def, hb']; nlinarith [mul_pos ha_pos (sub_pos.mpr hyx)]
      have hzx : z < x := by rw [hz_def, hb']; nlinarith [mul_pos hb_pos (sub_pos.mpr hyx)]
      have hzI : z ∈ I := hI hx hy ha hb hab
      have h1 := (hslope y hy z hzI x hx hyz hzx).1
      rw [div_le_div_iff₀ (sub_pos.mpr hyz) (sub_pos.mpr hyx)] at h1
      have hzy : z - y = a * (x - y) := by rw [hz_def, hb']; ring
      rw [hzy] at h1
      have hpos : 0 < x - y := sub_pos.mpr hyx
      have h2 : f z - f y ≤ a * (f x - f y) := by nlinarith
      rw [hb']; linarith

/-- Theorem 6.17 (Second derivative criterion for convexity): if $f$ is twice differentiable on
an open interval $I$, then $f$ is convex on $I \iff f''(x) \ge 0$ for all $x \in I$. -/
theorem convexOn_iff_second_deriv_nonneg {f : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hdiff : DifferentiableOn ℝ f I) (hdiff2 : DifferentiableOn ℝ (deriv f) I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, 0 ≤ deriv (deriv f) x := by
  have hIcc : ∀ {u v : ℝ}, u ∈ I → v ∈ I → Icc u v ⊆ I := fun hu hv =>
    hI_conv.ordConnected.out hu hv
  constructor
  · intro hconv x hx
    have hmono : MonotoneOn (deriv f) I := by
      intro u hu v hv huv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · set m := (u + v) / 2 with hm_def
        have hum : u < m := by linarith [hm_def]
        have hmv : m < v := by linarith [hm_def]
        have hmI : m ∈ I := hIcc hu hv ⟨hum.le, hmv.le⟩
        have hslope_u : deriv f u ≤ (f m - f u) / (m - u) := by
          have hdu : HasDerivAt f (deriv f u) u :=
            ((hdiff u hu).differentiableAt (hI_open.mem_nhds hu)).hasDerivAt
          have hlim : Tendsto (slope f u) (𝓝[>] u) (𝓝 (deriv f u)) :=
            (hasDerivAt_iff_tendsto_slope.mp hdu).mono_left
              (nhdsWithin_mono u fun t ht => ne_of_gt ht)
          refine le_of_tendsto hlim ?_
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith : u - 1 < u) hum)] with t htgt htm
          rw [slope_def_field]
          have htI : t ∈ I := hIcc hu hmI ⟨htgt.le, htm.2.le⟩
          exact ((convexOn_iff_slope hI_conv).mp hconv u hu t htI m hmI htgt htm.2).1
        have hslope_v : (f v - f m) / (v - m) ≤ deriv f v := by
          have hdv : HasDerivAt f (deriv f v) v :=
            ((hdiff v hv).differentiableAt (hI_open.mem_nhds hv)).hasDerivAt
          have hlim : Tendsto (slope f v) (𝓝[<] v) (𝓝 (deriv f v)) :=
            (hasDerivAt_iff_tendsto_slope.mp hdv).mono_left
              (nhdsWithin_mono v fun t ht => ne_of_lt ht)
          refine ge_of_tendsto hlim ?_
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hmv (by linarith : v < v + 1))] with t htlt htm
          rw [slope_def_field]
          have htI : t ∈ I := hIcc hmI hv ⟨htm.1.le, htlt.le⟩
          have h := ((convexOn_iff_slope hI_conv).mp hconv m hmI t htI v hv htm.1 htlt).2
          have hcomm : (f t - f v) / (t - v) = (f v - f t) / (v - t) := by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
          rw [hcomm]
          exact h
        have hmid := ((convexOn_iff_slope hI_conv).mp hconv u hu m hmI v hv hum hmv)
        exact hslope_u.trans ((hmid.1.trans hmid.2).trans hslope_v)
    have hd2x : HasDerivAt (deriv f) (deriv (deriv f) x) x :=
      ((hdiff2 x hx).differentiableAt (hI_open.mem_nhds hx)).hasDerivAt
    have hlim : Tendsto (slope (deriv f) x) (𝓝[>] x) (𝓝 (deriv (deriv f) x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd2x).mono_left
        (nhdsWithin_mono x fun t ht => ne_of_gt ht)
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hI_open.mem_nhds hx)] with t htgt htI
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hmono hx htI htgt.le)) (sub_pos.mpr htgt).le
  · intro hnonneg
    have hmono : MonotoneOn (deriv f) I := by
      intro u hu v hv huv
      exact (monotoneOn_iff_deriv_nonneg (hdiff2.continuousOn.mono (hIcc hu hv))
        (hdiff2.mono (Ioo_subset_Icc_self.trans (hIcc hu hv)))).mpr
        (fun t ht => hnonneg t (hIcc hu hv ⟨ht.1.le, ht.2.le⟩))
        ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩ huv
    rw [convexOn_iff_slope hI_conv]
    intro x hx z hz y hy hxz hzy
    obtain ⟨c₁, hc₁, hfc₁⟩ := mvt hxz (hdiff.continuousOn.mono (hIcc hx hz))
      (hdiff.mono (Ioo_subset_Icc_self.trans (hIcc hx hz)))
    obtain ⟨c₂, hc₂, hfc₂⟩ := mvt hzy (hdiff.continuousOn.mono (hIcc hz hy))
      (hdiff.mono (Ioo_subset_Icc_self.trans (hIcc hz hy)))
    have hc₁I : c₁ ∈ I := hIcc hx hz ⟨hc₁.1.le, hc₁.2.le⟩
    have hc₂I : c₂ ∈ I := hIcc hz hy ⟨hc₂.1.le, hc₂.2.le⟩
    have hle : (f z - f x) / (z - x) ≤ (f y - f z) / (y - z) := by
      rw [← hfc₁, ← hfc₂]
      exact hmono hc₁I hc₂I (hc₁.2.trans hc₂.1).le
    have hzx : 0 < z - x := sub_pos.mpr hxz
    have hyz : 0 < y - z := sub_pos.mpr hzy
    have hxy : 0 < y - x := by linarith
    rw [div_le_div_iff₀ hzx hyz] at hle
    constructor
    · rw [div_le_div_iff₀ hzx hxy]; nlinarith
    · rw [div_le_div_iff₀ hxy hyz]; nlinarith

/-- Theorem 6.18(a) (Jensen's inequality): if $f$ is convex on $I$, $x_1, \dots, x_n \in I$,
$t_1, \dots, t_n \ge 0$ with $\sum t_i = 1$, then $f(\sum t_i x_i) \le \sum t_i f(x_i)$. -/
theorem jensen_ineq {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {n : ℕ} {x t : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1) :
    f (∑ i, t i * x i) ≤ ∑ i, t i * f (x i) :=
  hf.map_sum_le (fun i _ => ht i) hsum (fun i _ => hx i)

/-- Theorem 6.18(b) (Jensen's inequality — strict equality case): if $f$ is strictly convex on
$I$ and all $t_i > 0$ with $\sum t_i = 1$, equality holds only when $x_1 = \dots = x_n$. -/
theorem jensen_strict_eq {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConvexOn ℝ I f)
    {n : ℕ} {x t : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1)
    (heq : f (∑ i, t i * x i) = ∑ i, t i * f (x i)) :
    ∀ i j : Fin n, x i = x j := by
  intro i j
  by_contra hne
  have hij : i ≠ j := fun h => hne (by rw [h])
  let P : Finset (Fin n) := {i, j}
  let R : Finset (Fin n) := Finset.univ \ P
  have hP_sum : ∑ k ∈ P, t k = t i + t j := by
    rw [Finset.sum_pair hij]
  have hP_x : ∑ k ∈ P, t k * x k = t i * x i + t j * x j := by
    rw [Finset.sum_pair hij]
  have hP_fx : ∑ k ∈ P, t k * f (x k) = t i * f (x i) + t j * f (x j) := by
    rw [Finset.sum_pair hij]
  have hsplit_t : (t i + t j) + ∑ k ∈ R, t k = 1 := by
    rw [← hP_sum, ← hsum]
    exact Finset.sum_add_sum_compl P t
  have hsplit_x : (t i * x i + t j * x j) + ∑ k ∈ R, t k * x k = ∑ k, t k * x k := by
    rw [← hP_x]
    exact Finset.sum_add_sum_compl P (fun k => t k * x k)
  have hsplit_fx : (t i * f (x i) + t j * f (x j)) + ∑ k ∈ R, t k * f (x k) =
      ∑ k, t k * f (x k) := by
    rw [← hP_fx]
    exact Finset.sum_add_sum_compl P (fun k => t k * f (x k))
  set s := t i + t j
  have hs_pos : 0 < s := add_pos (ht i) (ht j)
  have hR_nonneg : 0 ≤ ∑ k ∈ R, t k := Finset.sum_nonneg fun k _ => (ht k).le
  set u := (t i / s) * x i + (t j / s) * x j
  have hsum_s : t i / s + t j / s = 1 := by
    rw [← add_div, div_self hs_pos.ne']
  have hu_strict : f u < (t i / s) * f (x i) + (t j / s) * f (x j) := by
    have h1 := hf.2 (hx i) (hx j) hne (div_pos (ht i) hs_pos) (div_pos (ht j) hs_pos) hsum_s
    simpa only [u, smul_eq_mul] using h1
  have hu_mem : u ∈ I :=
    hf.1 (hx i) (hx j) (div_nonneg (ht i).le hs_pos.le) (div_nonneg (ht j).le hs_pos.le) hsum_s
  rcases eq_or_lt_of_le hR_nonneg with hR0 | hRpos
  · have hs1 : s = 1 := by linarith
    have hR_empty : ∀ k ∈ R, t k = 0 := fun k hk =>
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ => (ht l).le).mp hR0.symm k hk
    have hRx : ∑ k ∈ R, t k * x k = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hR_empty k hk, zero_mul]
    have hRfx : ∑ k ∈ R, t k * f (x k) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hR_empty k hk, zero_mul]
    have hx_eq : ∑ k, t k * x k = u := by
      rw [← hsplit_x, hRx, add_zero]; simp [u, hs1]
    have hfx_eq : ∑ k, t k * f (x k) = (t i / s) * f (x i) + (t j / s) * f (x j) := by
      rw [← hsplit_fx, hRfx, add_zero]; simp [hs1]
    rw [hx_eq, hfx_eq] at heq
    exact lt_irrefl _ (heq ▸ hu_strict)
  · set r := ∑ k ∈ R, t k
    have hsr : s + r = 1 := hsplit_t
    set v := ∑ k ∈ R, (t k / r) * x k
    have hR_sum1 : ∑ k ∈ R, t k / r = 1 := by
      rw [← Finset.sum_div, div_self hRpos.ne']
    have hv_mem : v ∈ I :=
      hf.1.sum_mem (fun k _ => div_nonneg (ht k).le hRpos.le) hR_sum1 (fun k _ => hx k)
    have hv_le : f v ≤ ∑ k ∈ R, (t k / r) * f (x k) :=
      hf.convexOn.map_sum_le (fun k _ => div_nonneg (ht k).le hRpos.le) hR_sum1 (fun k _ => hx k)
    have hx_comb : s • u + r • v = ∑ k, t k * x k := by
      rw [← hsplit_x]
      simp only [smul_eq_mul, u, v, Finset.mul_sum]
      congr 1
      · field_simp [hs_pos.ne']
      · refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hRpos.ne']
    have houter := hf.convexOn.2 hu_mem hv_mem hs_pos.le hRpos.le hsr
    rw [hx_comb] at houter
    simp only [smul_eq_mul] at houter
    have hstrict : s * f u + r * f v < ∑ k, t k * f (x k) := by
      rw [← hsplit_fx]
      have h1 : s * f u < t i * f (x i) + t j * f (x j) := by
        have := mul_lt_mul_of_pos_left hu_strict hs_pos
        have hEq : s * ((t i / s) * f (x i) + (t j / s) * f (x j)) =
            t i * f (x i) + t j * f (x j) := by field_simp [hs_pos.ne']
        linarith
      have h2 : r * f v ≤ ∑ k ∈ R, t k * f (x k) := by
        have := mul_le_mul_of_nonneg_left hv_le hRpos.le
        have hEq : r * ∑ k ∈ R, (t k / r) * f (x k) = ∑ k ∈ R, t k * f (x k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          field_simp [hRpos.ne']
        linarith
      linarith
    linarith

/-- Theorem 6.19 (Cauchy Mean Value Theorem): if $f, g$ are continuous on $[a, b]$,
differentiable on $(a, b)$, and $g'(x) \ne 0$ on $(a, b)$, then there is $c \in (a, b)$ with
$\frac{f(b) - f(a)}{g(b) - g(a)} = \frac{f'(c)}{g'(c)}$. -/
theorem cauchy_mvt {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0) :
    ∃ c ∈ Ioo a b, (f b - f a) / (g b - g a) = deriv f c / deriv g c := by
  have hgb_ne : g b - g a ≠ 0 := by
    intro h0
    obtain ⟨c, hc, hgc⟩ := rolle hab hg_cont hg_diff (sub_eq_zero.mp h0).symm
    exact hg' c hc hgc
  let h : ℝ → ℝ := fun x => (f b - f a) * g x - (g b - g a) * f x
  have hh_cont : ContinuousOn h (Icc a b) :=
    (hg_cont.const_mul _).sub (hf_cont.const_mul _)
  have hh_diff : DifferentiableOn ℝ h (Ioo a b) :=
    (hg_diff.const_mul _).sub (hf_diff.const_mul _)
  have hh_eq : h a = h b := by simp only [h]; ring
  obtain ⟨c, hc, hhc⟩ := rolle hab hh_cont hh_diff hh_eq
  have hfc := (hf_diff c hc).differentiableAt (Ioo_mem_nhds hc.1 hc.2)
  have hgc := (hg_diff c hc).differentiableAt (Ioo_mem_nhds hc.1 hc.2)
  have hderiv : deriv h c = (f b - f a) * deriv g c - (g b - g a) * deriv f c :=
    ((hgc.hasDerivAt.const_mul _).sub (hfc.hasDerivAt.const_mul _)).deriv
  rw [hderiv] at hhc
  refine ⟨c, hc, ?_⟩
  rw [div_eq_div_iff hgb_ne (hg' c hc)]
  linarith

/-- Theorem 6.20 (Simple L'Hôpital): if $f(a) = g(a) = 0$, $f, g$ are differentiable at $a$,
and $g'(a) \ne 0$, then $\lim_{x \to a} \frac{f(x)}{g(x)} = \frac{f'(a)}{g'(a)}$. -/
theorem simple_lhopital {f g : ℝ → ℝ} {a : ℝ}
    (hfa : f a = 0) (hga : g a = 0)
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (hg' : deriv g a ≠ 0) :
    Tendsto (fun x ↦ f x / g x) (𝓝[≠] a) (𝓝 (deriv f a / deriv g a)) := by
  have h1 : Tendsto (slope f a) (𝓝[≠] a) (𝓝 (deriv f a)) :=
    hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt
  have h2 : Tendsto (slope g a) (𝓝[≠] a) (𝓝 (deriv g a)) :=
    hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt
  refine (h1.div h2 hg').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hxne
  change slope f a x / slope g a x = f x / g x
  rw [slope_def_field, slope_def_field, hfa, hga, sub_zero, sub_zero,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hxne)]

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to a^+$, finite limit $L$). -/
theorem lhopital_zero_right {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] a) (𝓝 0)) (hg0 : Tendsto g (𝓝[>] a) (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 L) := by
  have _ := hg
  exact deriv.lhopital_zero_right_on_Ioo hab hf hg' hf0 hg0 hlim

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to a^+$, limit $+\infty$). -/
theorem lhopital_zero_right_atTop {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] a) (𝓝 0)) (hg0 : Tendsto g (𝓝[>] a) (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) atTop) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) atTop := by
  have _ := hg
  exact deriv.lhopital_zero_right_on_Ioo hab hf hg' hf0 hg0 hlim

private lemma lhopital_infty_right_atTop_aux {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hginf : Tendsto g (𝓝[>] a) atTop)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (ε / 4) (by positivity)
  set b₁ := a + min ((b - a) / 2) (δ₁ / 2)
  have hab₁ : a < b₁ := by
    have : 0 < min ((b - a) / 2) (δ₁ / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hb₁b : b₁ < b := by
    have : min ((b - a) / 2) (δ₁ / 2) ≤ (b - a) / 2 := min_le_left _ _
    linarith
  have hb₁_dist : b₁ - a < δ₁ := by
    have : min ((b - a) / 2) (δ₁ / 2) ≤ δ₁ / 2 := min_le_right _ _
    linarith
  set M := max (|g b₁| + 1) (2 * (|f b₁ - L * g b₁| + 1) / ε)
  have hlarge : ∀ᶠ x in 𝓝[>] a, M < g x := hginf.eventually (Ioi_mem_atTop M)
  obtain ⟨s, hs_open, ha_s, hs_sub⟩ := mem_nhdsWithin.mp hlarge
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hs_open a ha_s
  refine ⟨min (b₁ - a) δ₂, lt_min (sub_pos.mpr hab₁) hδ₂, fun x hx_gt hx_dist => ?_⟩
  have hx_lt_b₁ : x < b₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)] at hx_dist
    linarith [min_le_left (b₁ - a) δ₂]
  have hx_gx : M < g x :=
    hs_sub ⟨hball₂ (hx_dist.trans_le (min_le_right (b₁ - a) δ₂)), hx_gt⟩
  have hgx_gt1 : |g b₁| + 1 < g x := (le_max_left _ _).trans_lt hx_gx
  have hgx_pos : 0 < g x := by linarith [abs_nonneg (g b₁)]
  have hgx_gt2 : 2 * (|f b₁ - L * g b₁| + 1) / ε < g x := (le_max_right _ _).trans_lt hx_gx
  have hsub_Icc : Icc x b₁ ⊆ Ioo a b := fun t ht => ⟨hx_gt.trans_le ht.1, ht.2.trans_lt hb₁b⟩
  have hsub_Ioo : Ioo x b₁ ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub_Icc
  obtain ⟨c, hc, hcmvt⟩ := cauchy_mvt hx_lt_b₁
    (hf.continuousOn.mono hsub_Icc) (hg.continuousOn.mono hsub_Icc)
    (hf.mono hsub_Ioo) (hg.mono hsub_Ioo) (fun t ht => hg' t (hsub_Ioo ht))
  have hc_gt : a < c := hx_gt.trans hc.1
  have hc_dist : dist c a < δ₁ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
    linarith [hc.2]
  have hslope_c : |deriv f c / deriv g c - L| < ε / 4 := by
    have h1 := hball₁ hc_gt hc_dist
    rwa [Real.dist_eq] at h1
  have hgb_ne : g b₁ - g x ≠ 0 := by linarith [le_abs_self (g b₁)]
  have hfx_sub : f x - f b₁ = (deriv f c / deriv g c) * (g x - g b₁) := by
    have h1 : f b₁ - f x = (deriv f c / deriv g c) * (g b₁ - g x) :=
      (div_eq_iff hgb_ne).mp hcmvt
    linarith
  have hdecomp : f x / g x - L =
      (deriv f c / deriv g c - L) * (1 - g b₁ / g x) + (f b₁ - L * g b₁) / g x := by
    field_simp [hgx_pos.ne']
    linarith
  rw [Real.dist_eq, hdecomp]
  have hfactor : |1 - g b₁ / g x| ≤ 2 := by
    have h1 : |g b₁ / g x| ≤ 1 := by
      rw [abs_div, abs_of_pos hgx_pos, div_le_one hgx_pos]
      linarith
    calc |1 - g b₁ / g x| ≤ |(1 : ℝ)| + |g b₁ / g x| := abs_sub 1 (g b₁ / g x)
      _ ≤ 1 + 1 := by norm_num; linarith
      _ = 2 := by norm_num
  have hterm1 : |(deriv f c / deriv g c - L) * (1 - g b₁ / g x)| < ε / 2 := by
    rw [abs_mul]
    calc |deriv f c / deriv g c - L| * |1 - g b₁ / g x|
        ≤ |deriv f c / deriv g c - L| * 2 :=
          mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)
      _ < (ε / 4) * 2 := by linarith
      _ = ε / 2 := by ring
  have hterm2 : |(f b₁ - L * g b₁) / g x| < ε / 2 := by
    rw [abs_div, abs_of_pos hgx_pos, div_lt_iff₀ hgx_pos]
    have h1 : 2 * (|f b₁ - L * g b₁| + 1) < g x * ε := (div_lt_iff₀ hε).mp hgx_gt2
    linarith
  calc |(deriv f c / deriv g c - L) * (1 - g b₁ / g x) + (f b₁ - L * g b₁) / g x|
      ≤ |(deriv f c / deriv g c - L) * (1 - g b₁ / g x)| + |(f b₁ - L * g b₁) / g x| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := by ring

/-- Theorem 6.21 (L'Hôpital's Rule — Case II, $\cdot/\pm\infty$, $x \to a^+$, finite limit
$L$). -/
theorem lhopital_infty_right {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hginf : Tendsto g (𝓝[>] a) atTop ∨ Tendsto g (𝓝[>] a) atBot)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 L) := by
  rcases hginf with htop | hbot
  · exact lhopital_infty_right_atTop_aux hab hf hg hg' htop hlim
  · have htop : Tendsto (fun x => -g x) (𝓝[>] a) atTop := tendsto_neg_atBot_atTop.comp hbot
    have hg'_neg : ∀ x ∈ Ioo a b, deriv (fun t => -g t) x ≠ 0 := by
      intro x hx; change deriv (-g) x ≠ 0; rw [deriv.neg]; exact neg_ne_zero.mpr (hg' x hx)
    have hlim_neg : Tendsto (fun x => deriv (fun t => -f t) x / deriv (fun t => -g t) x)
        (𝓝[>] a) (𝓝 L) := by
      refine hlim.congr fun x => ?_
      change deriv f x / deriv g x = deriv (-f) x / deriv (-g) x
      rw [deriv.neg, deriv.neg, neg_div_neg_eq]
    have hres := lhopital_infty_right_atTop_aux hab hf.neg hg.neg hg'_neg htop hlim_neg
    refine hres.congr fun x => ?_
    exact neg_div_neg_eq (f x) (g x)

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to b^-$, finite limit $L$). -/
theorem lhopital_zero_left {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[<] b) (𝓝 0)) (hg0 : Tendsto g (𝓝[<] b) (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[<] b) (𝓝 L) := by
  have _ := hg
  exact deriv.lhopital_zero_left_on_Ioo hab hf hg' hf0 hg0 hlim

/-- Theorem 6.21 (L'Hôpital's Rule — Case II, $\cdot/\pm\infty$, $x \to b^-$, finite limit
$L$). -/
theorem lhopital_infty_left {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hginf : Tendsto g (𝓝[<] b) atTop ∨ Tendsto g (𝓝[<] b) atBot)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[<] b) (𝓝 L) := by
  have hfn : DifferentiableOn ℝ (f ∘ Neg.neg) (Ioo (-b) (-a)) := by
    intro x hx
    have hmem : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact (((hf (-x) hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)).comp x
      differentiableAt_id.neg).differentiableWithinAt
  have hgn : DifferentiableOn ℝ (g ∘ Neg.neg) (Ioo (-b) (-a)) := by
    intro x hx
    have hmem : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact (((hg (-x) hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)).comp x
      differentiableAt_id.neg).differentiableWithinAt
  have hderiv_f : ∀ x ∈ Ioo (-b) (-a), deriv (f ∘ Neg.neg) x = -deriv f (-x) := by
    intro x hx
    have hmem : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hd := ((hf (-x) hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)).hasDerivAt
    simpa using (hd.comp x (hasDerivAt_neg x)).deriv
  have hderiv_g : ∀ x ∈ Ioo (-b) (-a), deriv (g ∘ Neg.neg) x = -deriv g (-x) := by
    intro x hx
    have hmem : -x ∈ Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hd := ((hg (-x) hmem).differentiableAt (Ioo_mem_nhds hmem.1 hmem.2)).hasDerivAt
    simpa using (hd.comp x (hasDerivAt_neg x)).deriv
  have hgn' : ∀ x ∈ Ioo (-b) (-a), deriv (g ∘ Neg.neg) x ≠ 0 := by
    intro x hx
    rw [hderiv_g x hx]
    exact neg_ne_zero.mpr (hg' (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hginf' : Tendsto (g ∘ Neg.neg) (𝓝[>] (-b)) atTop ∨
      Tendsto (g ∘ Neg.neg) (𝓝[>] (-b)) atBot :=
    hginf.imp (fun h => h.comp tendsto_neg_nhdsGT_neg) (fun h => h.comp tendsto_neg_nhdsGT_neg)
  have hlim' : Tendsto (fun x => deriv (f ∘ Neg.neg) x / deriv (g ∘ Neg.neg) x)
      (𝓝[>] (-b)) (𝓝 L) := by
    refine (hlim.comp tendsto_neg_nhdsGT_neg).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_neg hab)] with x hx
    change deriv f (-x) / deriv g (-x) = deriv (f ∘ Neg.neg) x / deriv (g ∘ Neg.neg) x
    rw [hderiv_f x hx, hderiv_g x hx, neg_div_neg_eq]
  have hres := lhopital_infty_right (neg_lt_neg hab) hfn hgn hgn' hginf' hlim'
  have hback := hres.comp tendsto_neg_nhdsLT
  refine hback.congr fun x => ?_
  simp

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to +\infty$, finite limit $L$). -/
theorem lhopital_zero_atTop {f g : ℝ → ℝ} {a L : ℝ}
    (hf : DifferentiableOn ℝ f (Ioi a)) (hg : DifferentiableOn ℝ g (Ioi a))
    (hg' : ∀ x ∈ Ioi a, deriv g x ≠ 0)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := by
  have _ := hg
  exact deriv.lhopital_zero_atTop_on_Ioi hf hg' hf0 hg0 hlim

/-- Theorem 6.21 (L'Hôpital's Rule — Case II, $\cdot/\pm\infty$, $x \to +\infty$, finite limit
$L$). -/
theorem lhopital_infty_atTop {f g : ℝ → ℝ} {a L : ℝ}
    (hf : DifferentiableOn ℝ f (Ioi a)) (hg : DifferentiableOn ℝ g (Ioi a))
    (hg' : ∀ x ∈ Ioi a, deriv g x ≠ 0)
    (hginf : Tendsto g atTop atTop ∨ Tendsto g atTop atBot)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := by
  set a' := 1 + max a 0
  have haa' : a < a' := lt_of_le_of_lt (le_max_left a 0) (lt_one_add _)
  have ha'_pos : 0 < a' := lt_of_le_of_lt (le_max_right a 0) (lt_one_add _)
  have hinv_gt : ∀ x ∈ Ioo 0 a'⁻¹, a < x⁻¹ := fun x hx =>
    haa'.trans ((lt_inv_comm₀ ha'_pos hx.1).mpr hx.2)
  have hfi : DifferentiableOn ℝ (f ∘ Inv.inv) (Ioo 0 a'⁻¹) := by
    intro x hx
    have hmem : x⁻¹ ∈ Ioi a := hinv_gt x hx
    exact (((hf x⁻¹ hmem).differentiableAt (Ioi_mem_nhds hmem)).comp x
      (differentiableAt_inv hx.1.ne')).differentiableWithinAt
  have hgi : DifferentiableOn ℝ (g ∘ Inv.inv) (Ioo 0 a'⁻¹) := by
    intro x hx
    have hmem : x⁻¹ ∈ Ioi a := hinv_gt x hx
    exact (((hg x⁻¹ hmem).differentiableAt (Ioi_mem_nhds hmem)).comp x
      (differentiableAt_inv hx.1.ne')).differentiableWithinAt
  have hderiv_f : ∀ x ∈ Ioo 0 a'⁻¹, deriv (f ∘ Inv.inv) x = deriv f x⁻¹ * -(x ^ 2)⁻¹ := by
    intro x hx
    have hmem : x⁻¹ ∈ Ioi a := hinv_gt x hx
    have hd := ((hf x⁻¹ hmem).differentiableAt (Ioi_mem_nhds hmem)).hasDerivAt
    exact (hd.comp x (hasDerivAt_inv hx.1.ne')).deriv
  have hderiv_g : ∀ x ∈ Ioo 0 a'⁻¹, deriv (g ∘ Inv.inv) x = deriv g x⁻¹ * -(x ^ 2)⁻¹ := by
    intro x hx
    have hmem : x⁻¹ ∈ Ioi a := hinv_gt x hx
    have hd := ((hg x⁻¹ hmem).differentiableAt (Ioi_mem_nhds hmem)).hasDerivAt
    exact (hd.comp x (hasDerivAt_inv hx.1.ne')).deriv
  have hgi' : ∀ x ∈ Ioo 0 a'⁻¹, deriv (g ∘ Inv.inv) x ≠ 0 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    rw [hderiv_g x hx]
    exact mul_ne_zero (hg' x⁻¹ (hinv_gt x hx)) (neg_ne_zero.mpr (by positivity))
  have hginf' : Tendsto (g ∘ Inv.inv) (𝓝[>] 0) atTop ∨
      Tendsto (g ∘ Inv.inv) (𝓝[>] 0) atBot :=
    hginf.imp (fun h => h.comp tendsto_inv_nhdsGT_zero) (fun h => h.comp tendsto_inv_nhdsGT_zero)
  have hlim' : Tendsto (fun x => deriv (f ∘ Inv.inv) x / deriv (g ∘ Inv.inv) x)
      (𝓝[>] 0) (𝓝 L) := by
    refine (hlim.comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr ha'_pos)] with x hx
    have hx0 : 0 < x := hx.1
    change deriv f x⁻¹ / deriv g x⁻¹ = deriv (f ∘ Inv.inv) x / deriv (g ∘ Inv.inv) x
    rw [hderiv_f x hx, hderiv_g x hx,
      mul_div_mul_right _ _ (neg_ne_zero.mpr (by positivity : (x ^ 2)⁻¹ ≠ 0))]
  have hres := lhopital_infty_right (inv_pos.mpr ha'_pos) hfi hgi hgi' hginf' hlim'
  have hback := hres.comp tendsto_inv_atTop_nhdsGT_zero
  refine hback.congr fun x => ?_
  simp

private lemma darboux_lt {f : ℝ → ℝ} {α β k : ℝ} (hαβ : α < β)
    (hdiff : DifferentiableOn ℝ f (Icc α β))
    (hk1 : derivWithin f (Icc α β) α < k)
    (hk2 : k < derivWithin f (Icc α β) β) :
    ∃ c ∈ Ioo α β, deriv f c = k := by
  let g : ℝ → ℝ := fun x => f x - k * x
  have hg_diff : DifferentiableOn ℝ g (Icc α β) :=
    hdiff.sub (differentiableOn_id.const_mul k)
  obtain ⟨_, _, c, hc, hmin⟩ := evt_attains hαβ.le hg_diff.continuousOn
  have hc_ne_α : c ≠ α := by
    intro hcα
    have hdg : HasDerivWithinAt g (derivWithin f (Icc α β) α - k) (Icc α β) α := by
      have hfα := (hdiff α ⟨le_rfl, hαβ.le⟩).hasDerivWithinAt
      have hlα : HasDerivWithinAt (fun x => k * x) k (Icc α β) α := by
        simpa using (hasDerivWithinAt_id α (Icc α β)).const_mul k
      exact hfα.sub hlα
    have hslope : Tendsto (slope g α) (𝓝[Icc α β \ {α}] α) (𝓝 (derivWithin f (Icc α β) α - k)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdg
    have hneg : ∀ᶠ x in 𝓝[Icc α β \ {α}] α, slope g α x < 0 :=
      hslope.eventually (Iio_mem_nhds (sub_neg.mpr hk1))
    have hIoc : Ioc α β = Icc α β \ {α} := by
      ext x; simp only [mem_Ioc, Set.mem_sdiff]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1.ne'⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩
    rw [← hIoc, nhdsWithin_Ioc_eq_nhdsGT hαβ] at hneg
    have hboth := hneg.and (Ioo_mem_nhdsGT hαβ)
    obtain ⟨x, hxslope, hxIoo⟩ := hboth.exists
    rw [slope_def_field] at hxslope
    have hpos : 0 < x - α := sub_pos.mpr hxIoo.1
    have hgx : g x < g α := by
      by_contra! hge
      exact not_le.mpr hxslope (div_nonneg (sub_nonneg.mpr hge) hpos.le)
    have hle := (hmin x ⟨hxIoo.1.le, hxIoo.2.le⟩).1
    rw [hcα] at hle
    linarith
  have hc_ne_β : c ≠ β := by
    intro hcβ
    have hdg : HasDerivWithinAt g (derivWithin f (Icc α β) β - k) (Icc α β) β := by
      have hfβ := (hdiff β ⟨hαβ.le, le_rfl⟩).hasDerivWithinAt
      have hlβ : HasDerivWithinAt (fun x => k * x) k (Icc α β) β := by
        simpa using (hasDerivWithinAt_id β (Icc α β)).const_mul k
      exact hfβ.sub hlβ
    have hslope : Tendsto (slope g β) (𝓝[Icc α β \ {β}] β) (𝓝 (derivWithin f (Icc α β) β - k)) :=
      hasDerivWithinAt_iff_tendsto_slope.mp hdg
    have hpos_ev : ∀ᶠ x in 𝓝[Icc α β \ {β}] β, 0 < slope g β x :=
      hslope.eventually (Ioi_mem_nhds (sub_pos.mpr hk2))
    have hIco : Ico α β = Icc α β \ {β} := by
      ext x; simp only [mem_Ico, Set.mem_sdiff]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, h2.ne⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩; exact ⟨h1, lt_of_le_of_ne h2 hne⟩
    rw [← hIco, nhdsWithin_Ico_eq_nhdsLT hαβ] at hpos_ev
    have hboth := hpos_ev.and (Ioo_mem_nhdsLT hαβ)
    obtain ⟨x, hxslope, hxIoo⟩ := hboth.exists
    rw [slope_def_field] at hxslope
    have hneg_sub : x - β < 0 := sub_neg.mpr hxIoo.2
    have hgx : g x < g β := by
      by_contra! hge
      exact not_le.mpr hxslope (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) hneg_sub.le)
    have hle := (hmin x ⟨hxIoo.1.le, hxIoo.2.le⟩).1
    rw [hcβ] at hle
    linarith
  have hc_Ioo : c ∈ Ioo α β :=
    ⟨lt_of_le_of_ne hc.1 (Ne.symm hc_ne_α), lt_of_le_of_ne hc.2 hc_ne_β⟩
  have hloc : IsLocalMin g c :=
    Filter.eventually_of_mem (Ioo_mem_nhds hc_Ioo.1 hc_Ioo.2) fun x hx =>
      (hmin x ⟨hx.1.le, hx.2.le⟩).1
  have hdg0 : deriv g c = 0 := hloc.deriv_eq_zero
  have hfc := (hdiff c hc).differentiableAt (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
  have hdg_eq : deriv g c = deriv f c - k := by
    have hl : HasDerivAt (fun x => k * x) k c := by simpa using (hasDerivAt_id c).const_mul k
    exact (hfc.hasDerivAt.sub hl).deriv
  exact ⟨c, hc_Ioo, sub_eq_zero.mp (hdg_eq ▸ hdg0)⟩

/-- Theorem 6.22 (Darboux's Theorem): if $f$ is differentiable on $[\alpha, \beta]$ and $k$ lies
strictly between $f'(\alpha)$ and $f'(\beta)$, then $f'(c) = k$ for some $c \in (\alpha, \beta)$. -/
theorem darboux {f : ℝ → ℝ} {α β k : ℝ} (hαβ : α < β)
    (hdiff : DifferentiableOn ℝ f (Icc α β))
    (hk : (derivWithin f (Icc α β) α < k ∧ k < derivWithin f (Icc α β) β) ∨
          (derivWithin f (Icc α β) β < k ∧ k < derivWithin f (Icc α β) α)) :
    ∃ c ∈ Ioo α β, deriv f c = k := by
  rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact darboux_lt hαβ hdiff h1 h2
  · have hneg1 : derivWithin (-f) (Icc α β) α < -k := by
      rw [derivWithin.neg]; linarith
    have hneg2 : -k < derivWithin (-f) (Icc α β) β := by
      rw [derivWithin.neg]; linarith
    obtain ⟨c, hc, hfc⟩ := darboux_lt hαβ hdiff.neg hneg1 hneg2
    rw [deriv.neg] at hfc
    exact ⟨c, hc, by linarith⟩

/-! ## Chapter 7: Taylor's theorem and Newton's method -/

/-- Definition 7.1 (Linear approximation / linearization): $L_a(x) = f(a) + f'(a)(x - a)$. -/
def linearApprox (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  f a + deriv f a * (x - a)

/-- Theorem 7.2(1): $L_a(a) = f(a)$. -/
theorem linearApprox_self (f : ℝ → ℝ) (a : ℝ) :
    linearApprox f a a = f a := by
  simp [linearApprox]

/-- Theorem 7.2(2): $L_a'(a) = f'(a)$. -/
theorem linearApprox_deriv (f : ℝ → ℝ) (a : ℝ) :
    HasDerivAt (linearApprox f a) (deriv f a) a := by
  change HasDerivAt (fun x => f a + deriv f a * (x - a)) (deriv f a) a
  have h : HasDerivAt (fun x => f a + deriv f a * (x - a)) (deriv f a * 1) a :=
    (((hasDerivAt_id a).sub_const a).const_mul (deriv f a)).const_add (f a)
  simpa using h

/-- Theorem 7.2(3): $L_a$ is the unique polynomial of degree $\le 1$ matching $f(a)$ and
$f'(a)$. -/
theorem linearApprox_unique (f : ℝ → ℝ) (a : ℝ) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ 1) (hval : p.eval a = f a)
    (hder : p.derivative.eval a = deriv f a) :
    ∀ x : ℝ, p.eval x = linearApprox f a x := by
  have hp : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    rw [Polynomial.as_sum_range_C_mul_X_pow' p (by omega : p.natDegree < 2),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hder_eq : p.coeff 1 = deriv f a := by
    have h1 : p.derivative = Polynomial.C (p.coeff 1) := by
      conv_lhs => rw [hp]
      simp
    simpa [h1] using hder
  have hval_eq : p.coeff 0 + p.coeff 1 * a = f a := by
    rw [hp] at hval
    simpa using hval
  intro x
  rw [hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    linearApprox]
  rw [hder_eq] at hval_eq ⊢
  linarith

/-- Definition 7.3 (Taylor polynomial on a set $s$):
$P_{n,a}(x) = \sum_{k=0}^n \frac{f^{(k)}(a)}{k!} (x - a)^k$, using derivatives within $s$
(so one-sided derivatives are used at endpoints of $s = [\alpha, \beta]$). -/
def taylorPolyWithin (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    iteratedDerivWithin k f s a / (Nat.factorial k : ℝ) * (x - a) ^ k

/-- Definition 7.3 (Taylor polynomial on $\mathbb{R}$):
$P_{n,a}(x) = \sum_{k=0}^n \frac{f^{(k)}(a)}{k!} (x - a)^k$. -/
def taylorPoly (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    iteratedDeriv k f a / (Nat.factorial k : ℝ) * (x - a) ^ k

/-- Definition 7.3 (Taylor remainder): $R_{n,a}(x) = f(x) - P_{n,a}(x)$. -/
def taylorRemainderWithin (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  f x - taylorPolyWithin f s n a x

private lemma iteratedDeriv_sub_pow (k j : ℕ) (a : ℝ) :
    iteratedDeriv k (fun t : ℝ => (t - a) ^ j) =
      fun t => (Nat.descFactorial j k : ℝ) * (t - a) ^ (j - k) := by
  induction k with
  | zero =>
    ext t; simp
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    cases hjk : j - k with
    | zero =>
      have hle : j ≤ k := Nat.sub_eq_zero_iff_le.mp hjk
      have hdesc : Nat.descFactorial j (k + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_le hle)
      have hconst : (fun x : ℝ => (Nat.descFactorial j k : ℝ) * (x - a) ^ 0) =
          fun _ => (Nat.descFactorial j k : ℝ) := by
        ext x; simp
      rw [hconst, deriv_const, hdesc]
      simp
    | succ m =>
      have hder : HasDerivAt (fun x : ℝ => (Nat.descFactorial j k : ℝ) * (x - a) ^ (m + 1))
          ((Nat.descFactorial j k : ℝ) * (((m + 1 : ℕ) : ℝ) * (t - a) ^ m)) t := by
        simpa using (((hasDerivAt_id t).sub_const a).pow (m + 1)).const_mul
          (Nat.descFactorial j k : ℝ)
      rw [hder.deriv]
      have hsub : j - (k + 1) = m := by omega
      have hdesc : Nat.descFactorial j (k + 1) = (m + 1) * Nat.descFactorial j k := by
        rw [Nat.descFactorial_succ, hjk]
      rw [hsub, hdesc]
      push_cast
      ring

private lemma iteratedDeriv_poly_sum (k : ℕ) (a : ℝ) (s : Finset ℕ) (c : ℕ → ℝ) :
    iteratedDeriv k (fun t : ℝ => ∑ j ∈ s, c j * (t - a) ^ j) =
      fun t => ∑ j ∈ s, c j * ((Nat.descFactorial j k : ℝ) * (t - a) ^ (j - k)) := by
  induction k with
  | zero =>
    ext t; simp
  | succ k ih =>
    ext t
    rw [iteratedDeriv_succ, ih]
    have hterm : ∀ j ∈ s, HasDerivAt
        (fun x : ℝ => c j * ((Nat.descFactorial j k : ℝ) * (x - a) ^ (j - k)))
        (c j * ((Nat.descFactorial j (k + 1) : ℝ) * (t - a) ^ (j - (k + 1)))) t := by
      intro j _
      have h1 : HasDerivAt (fun x : ℝ => (Nat.descFactorial j k : ℝ) * (x - a) ^ (j - k))
          ((Nat.descFactorial j (k + 1) : ℝ) * (t - a) ^ (j - (k + 1))) t := by
        have hstep := congrFun (iteratedDeriv_sub_pow (k + 1) j a) t
        rw [iteratedDeriv_succ, iteratedDeriv_sub_pow k j a] at hstep
        have hdiff : DifferentiableAt ℝ
            (fun x : ℝ => (Nat.descFactorial j k : ℝ) * (x - a) ^ (j - k)) t := by
          fun_prop
        simpa [hstep] using hdiff.hasDerivAt
      exact h1.const_mul (c j)
    exact (HasDerivAt.fun_sum hterm).deriv

/-- Definition 7.3 (Derivative matching property): $P_{n,a}^{(k)}(a) = f^{(k)}(a)$ for all
$k \le n$. -/
theorem taylorPoly_iteratedDeriv (f : ℝ → ℝ) (n : ℕ) (a : ℝ) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (taylorPoly f n a) a = iteratedDeriv k f a := by
  change iteratedDeriv k (fun t => ∑ j ∈ Finset.range (n + 1),
      (iteratedDeriv j f a / (Nat.factorial j : ℝ)) * (t - a) ^ j) a = _
  rw [congrFun (iteratedDeriv_poly_sum k a (Finset.range (n + 1))
    (fun j => iteratedDeriv j f a / (Nat.factorial j : ℝ))) a]
  rw [Finset.sum_eq_single k]
  · simp only [Nat.descFactorial_self, Nat.sub_self, sub_self, pow_zero, mul_one]
    exact div_mul_cancel₀ _ (by positivity)
  · intro j _ hjk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · have hpos : j - k ≠ 0 := by omega
      simp [sub_self, zero_pow hpos]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

private lemma iterate_derivative_comp_X_add_C (p : Polynomial ℝ) (a : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (p.comp (Polynomial.X + Polynomial.C a)) =
      (Polynomial.derivative^[k] p).comp (Polynomial.X + Polynomial.C a) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [Polynomial.derivative_comp]
    simp [ih]

private lemma coeff_zero_iterate_derivative (r : Polynomial ℝ) (k : ℕ) :
    (Polynomial.derivative^[k] r).eval 0 = (Nat.factorial k : ℝ) * r.coeff k := by
  have hgen : ∀ k (m : ℕ) (r : Polynomial ℝ),
      (Polynomial.derivative^[k] r).coeff m =
        (Nat.descFactorial (m + k) k : ℝ) * r.coeff (m + k) := by
    intro k
    induction k with
    | zero => intro m r; simp
    | succ k ih =>
      intro m r
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, ih (m + 1) r]
      have h1 : m + 1 + k = m + (k + 1) := by omega
      rw [h1]
      have hdesc : Nat.descFactorial (m + (k + 1)) (k + 1) =
          (m + 1) * Nat.descFactorial (m + (k + 1)) k := by
        rw [Nat.descFactorial_succ]
        have : m + (k + 1) - k = m + 1 := by omega
        rw [this]
      rw [hdesc]
      push_cast
      ring
  rw [← Polynomial.coeff_zero_eq_eval_zero, hgen k 0 r, zero_add, Nat.descFactorial_self]

/-- Definition 7.3 (Uniqueness of Taylor polynomial): $P_{n,a}$ is the unique polynomial of
degree $\le n$ whose derivatives up to order $n$ at $a$ match those of $f$. -/
theorem taylorPoly_unique (f : ℝ → ℝ) (n : ℕ) (a : ℝ) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ n)
    (hder : ∀ k ≤ n, (Polynomial.derivative^[k] p).eval a = iteratedDeriv k f a) :
    ∀ x : ℝ, p.eval x = taylorPoly f n a x := by
  let r : Polynomial ℝ := p.comp (Polynomial.X + Polynomial.C a)
  have hr_deg : r.natDegree ≤ n := by
    calc r.natDegree ≤ p.natDegree * (Polynomial.X + Polynomial.C a).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ n * 1 := by
          have h1 : (Polynomial.X + Polynomial.C a).natDegree ≤ 1 := by
            compute_degree!
          exact Nat.mul_le_mul hdeg h1
      _ = n := mul_one n
  have hr_coeff : ∀ k ≤ n, r.coeff k = iteratedDeriv k f a / (Nat.factorial k : ℝ) := by
    intro k hk
    have h1 := coeff_zero_iterate_derivative r k
    rw [iterate_derivative_comp_X_add_C, Polynomial.eval_comp] at h1
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add] at h1
    rw [hder k hk] at h1
    rw [eq_div_iff (by positivity : (Nat.factorial k : ℝ) ≠ 0), mul_comm]
    exact h1.symm
  intro x
  have heval : p.eval x = r.eval (x - a) := by
    simp [r, Polynomial.eval_comp]
  rw [heval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hr_deg), taylorPoly]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hr_coeff k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma taylorWithinEval_eq_taylorPolyWithin (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (a x : ℝ) :
    taylorWithinEval f n s a x = taylorPolyWithin f s n a x := by
  rw [taylor_within_apply, taylorPolyWithin]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_eq_mul]
  ring

/-- Theorem 7.4 (Taylor's Theorem, Lagrange remainder): if $f, f', \dots, f^{(n)}$ are
continuous on $I = [\alpha, \beta]$ and $f^{(n+1)}$ exists on $(\alpha, \beta)$, then for every
$a, x \in I$ with $x \ne a$ there is $c$ strictly between $a$ and $x$ with
$f(x) = P_{n,a}(x) + \frac{f^{(n+1)}(c)}{(n+1)!} (x - a)^{n+1}$. -/
theorem taylor_lagrange {f : ℝ → ℝ} {α β a x : ℝ} {n : ℕ}
    (hαβ : α < β)
    (hcont : ContDiffOn ℝ n f (Icc α β))
    (hdiff : DifferentiableOn ℝ (iteratedDerivWithin n f (Icc α β)) (Ioo α β))
    (ha : a ∈ Icc α β) (hx : x ∈ Icc α β) (hxa : x ≠ a) :
    ∃ c ∈ Ioo (min a x) (max a x),
      f x = taylorPolyWithin f (Icc α β) n a x +
        iteratedDerivWithin (n + 1) f (Icc α β) c / (Nat.factorial (n + 1) : ℝ) *
          (x - a) ^ (n + 1) := by
  have hlt : min a x < max a x := min_lt_max.mpr hxa.symm
  have hIcc_sub : Icc (min a x) (max a x) ⊆ Icc α β :=
    Icc_subset_Icc (le_min ha.1 hx.1) (max_le ha.2 hx.2)
  have hIoo_sub : Ioo (min a x) (max a x) ⊆ Ioo α β :=
    Ioo_subset_Ioo (le_min ha.1 hx.1) (max_le ha.2 hx.2)
  let P : ℝ → ℝ := fun t => taylorWithinEval f n (Icc α β) t x
  let P' : ℝ → ℝ := fun t => ((n.factorial : ℝ)⁻¹ * (x - t) ^ n) *
    iteratedDerivWithin (n + 1) f (Icc α β) t
  let g : ℝ → ℝ := fun t => (x - t) ^ (n + 1)
  let g' : ℝ → ℝ := fun t => -((n + 1 : ℕ) : ℝ) * (x - t) ^ n
  have hP_cont : ContinuousOn P (Icc (min a x) (max a x)) :=
    (continuousOn_taylorWithinEval (uniqueDiffOn_Icc hαβ) hcont).mono hIcc_sub
  have hP_deriv : ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt P (P' t) t := by
    intro t ht
    simpa [P, P', smul_eq_mul] using
      taylorWithinEval_hasDerivAt_Ioo x hαβ (hIoo_sub ht) hcont hdiff
  have hg_cont : ContinuousOn g (Icc (min a x) (max a x)) := by fun_prop
  have hg_deriv : ∀ t ∈ Ioo (min a x) (max a x), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun y : ℝ => x - y) (-1) t := (hasDerivAt_id t).const_sub x
    have h2 := h1.pow (n + 1)
    exact h2.congr_deriv (by simp only [g', Nat.add_sub_cancel]; ring)
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope P P' hlt hP_cont hP_deriv
    g g' hg_cont hg_deriv
  refine ⟨c, hc, ?_⟩
  have hxc_ne : x - c ≠ 0 := by
    intro h0
    have hcx : c = x := (sub_eq_zero.mp h0).symm
    subst hcx
    rcases le_total a c with hac | hca
    · rw [max_eq_right hac] at hc; exact lt_irrefl _ hc.2
    · rw [min_eq_right hca] at hc; exact lt_irrefl _ hc.1
  have hPx : P x = f x := taylorWithinEval_self f n (Icc α β) x
  have hPa : P a = taylorPolyWithin f (Icc α β) n a x :=
    taylorWithinEval_eq_taylorPolyWithin f (Icc α β) n a x
  have hgx : g x = 0 := by simp [g]
  have hga : g a = (x - a) ^ (n + 1) := rfl
  have hfac : ((Nat.factorial (n + 1) : ℝ)) = ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hcomm : (g x - g a) * P' c = (P x - P a) * g' c := by
    rcases lt_or_gt_of_ne hxa.symm with hax | hxa'
    · rw [min_eq_left hax.le, max_eq_right hax.le] at hratio
      exact hratio
    · rw [min_eq_right hxa'.le, max_eq_left hxa'.le] at hratio
      linarith
  rw [hgx, hga, hPx, hPa, zero_sub] at hcomm
  simp only [P', g'] at hcomm
  have hpow_ne : (x - c) ^ n ≠ 0 := pow_ne_zero n hxc_ne
  have hfn_ne : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hcancel : (f x - taylorPolyWithin f (Icc α β) n a x) * ((n + 1 : ℕ) : ℝ) =
      (x - a) ^ (n + 1) * (n.factorial : ℝ)⁻¹ *
        iteratedDerivWithin (n + 1) f (Icc α β) c := by
    apply mul_right_cancel₀ hpow_ne
    linarith
  have hdiv_eq : f x - taylorPolyWithin f (Icc α β) n a x =
      iteratedDerivWithin (n + 1) f (Icc α β) c / (Nat.factorial (n + 1) : ℝ) *
        (x - a) ^ (n + 1) := by
    apply mul_right_cancel₀ hn1_ne
    rw [hcancel, hfac]
    have : iteratedDerivWithin (n + 1) f (Icc α β) c /
        (((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ)) * (x - a) ^ (n + 1) * ((n + 1 : ℕ) : ℝ) =
        (x - a) ^ (n + 1) * (n.factorial : ℝ)⁻¹ *
          iteratedDerivWithin (n + 1) f (Icc α β) c := by
      rw [div_eq_mul_inv, mul_inv]
      have hmul : ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) = 1 := inv_mul_cancel₀ hn1_ne
      calc iteratedDerivWithin (n + 1) f (Icc α β) c *
            (((n + 1 : ℕ) : ℝ)⁻¹ * (Nat.factorial n : ℝ)⁻¹) * (x - a) ^ (n + 1) *
            ((n + 1 : ℕ) : ℝ)
          = (x - a) ^ (n + 1) * (Nat.factorial n : ℝ)⁻¹ *
              iteratedDerivWithin (n + 1) f (Icc α β) c *
              (((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [hmul, mul_one]
    exact this.symm
  linarith

/-- Theorem 7.5 (Taylor error bound): if $f^{(n+1)}$ is continuous on $[\alpha, \beta]$ and
$a \in [\alpha, \beta]$, with $M = \sup\{|f^{(n+1)}(t)| : t \in [\alpha, \beta]\}$, then for
every $x \in [\alpha, \beta]$, $|f(x) - P_{n,a}(x)| \le \frac{M}{(n+1)!} |x - a|^{n+1}$. -/
theorem taylor_error_bound {f : ℝ → ℝ} {α β a x : ℝ} {n : ℕ}
    (hαβ : α < β)
    (hcont : ContDiffOn ℝ (n + 1 : ℕ) f (Icc α β))
    (ha : a ∈ Icc α β) (hx : x ∈ Icc α β) :
    let M := sSup ((fun t ↦ |iteratedDerivWithin (n + 1) f (Icc α β) t|) '' Icc α β)
    |taylorRemainderWithin f (Icc α β) n a x| ≤
      M / (Nat.factorial (n + 1) : ℝ) * |x - a| ^ (n + 1) := by
  intro M
  have hcont_n1 : ContinuousOn (iteratedDerivWithin (n + 1) f (Icc α β)) (Icc α β) :=
    hcont.continuousOn_iteratedDerivWithin (by norm_cast) (uniqueDiffOn_Icc hαβ)
  have hbdd : BddAbove ((fun t ↦ |iteratedDerivWithin (n + 1) f (Icc α β) t|) '' Icc α β) :=
    (isCompact_Icc.image_of_continuousOn hcont_n1.abs).bddAbove
  have hM_ge : ∀ t ∈ Icc α β, |iteratedDerivWithin (n + 1) f (Icc α β) t| ≤ M :=
    fun t ht => le_csSup hbdd ⟨t, ht, rfl⟩
  by_cases hxa : x = a
  · subst hxa
    have hrem : taylorRemainderWithin f (Icc α β) n x x = 0 := by
      rw [taylorRemainderWithin, ← taylorWithinEval_eq_taylorPolyWithin,
        taylorWithinEval_self, sub_self]
    rw [hrem, abs_zero, sub_self, abs_zero, zero_pow (Nat.succ_ne_zero n), mul_zero]
  · have hcont_n : ContDiffOn ℝ n f (Icc α β) :=
      hcont.of_le (by exact_mod_cast Nat.le_succ n)
    have hdiff_n : DifferentiableOn ℝ (iteratedDerivWithin n f (Icc α β)) (Ioo α β) :=
      (hcont.differentiableOn_iteratedDerivWithin (by exact_mod_cast Nat.lt_succ_self n)
        (uniqueDiffOn_Icc hαβ)).mono Ioo_subset_Icc_self
    obtain ⟨c, hc, hlag⟩ := taylor_lagrange hαβ hcont_n hdiff_n ha hx hxa
    have hc_mem : c ∈ Icc α β :=
      ⟨(le_min ha.1 hx.1).trans hc.1.le, hc.2.le.trans (max_le ha.2 hx.2)⟩
    have hrem : taylorRemainderWithin f (Icc α β) n a x =
        iteratedDerivWithin (n + 1) f (Icc α β) c / (Nat.factorial (n + 1) : ℝ) *
          (x - a) ^ (n + 1) := by
      rw [taylorRemainderWithin, hlag]; ring
    rw [hrem, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ)),
      abs_pow]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hM_ge c hc_mem) (by positivity)) (by positivity)

/-- Theorem 7.6 ($e$ is irrational). -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  have hq_pos : 0 < q.den := q.pos
  set n := max 3 q.den
  have hn3 : 3 ≤ n := le_max_left 3 q.den
  have hnq : q.den ≤ n := le_max_right 3 q.den
  have hdiff_iter : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      iteratedDerivWithin k Real.exp (Icc 0 1) t = Real.exp t := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ, derivWithin_congr (fun y hy => ih y hy) (ih t ht)]
      exact (Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)
  have hcont : ContDiffOn ℝ (n : ℕ) Real.exp (Icc 0 1) := Real.contDiff_exp.contDiffOn
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin n Real.exp (Icc 0 1)) (Ioo 0 1) :=
    Real.differentiable_exp.differentiableOn.congr
      (fun t ht => hdiff_iter n t (Ioo_subset_Icc_self ht))
  obtain ⟨c, hc, hlag⟩ := taylor_lagrange (a := (0 : ℝ)) (x := (1 : ℝ)) zero_lt_one hcont hdiff
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_ne_zero
  simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hc
  have hpoly : taylorPolyWithin Real.exp (Icc 0 1) n 0 1 =
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) := by
    rw [taylorPolyWithin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdiff_iter k 0 ⟨le_rfl, zero_le_one⟩, Real.exp_zero, sub_zero, one_pow, mul_one]
  rw [hpoly, hdiff_iter (n + 1) c ⟨hc.1.le, hc.2.le⟩, sub_zero, one_pow, mul_one] at hlag
  have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hc_lt : Real.exp c < 3 := (Real.exp_lt_exp.mpr hc.2).trans hexp_lt
  have hrem_pos : 0 < Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) := by
    rw [hlag, add_sub_cancel_left]
    have := Real.exp_pos c
    positivity
  have hrem_lt : Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) <
      3 / (Nat.factorial (n + 1) : ℝ) := by
    rw [hlag, add_sub_cancel_left]
    exact div_lt_div_of_pos_right hc_lt (by positivity)
  have hmul_pos : 0 < (Nat.factorial n : ℝ) *
      (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) :=
    mul_pos (by positivity) hrem_pos
  have hmul_lt_one : (Nat.factorial n : ℝ) *
      (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) < 1 := by
    have h1 : (Nat.factorial n : ℝ) *
        (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) <
        (Nat.factorial n : ℝ) * (3 / (Nat.factorial (n + 1) : ℝ)) :=
      mul_lt_mul_of_pos_left hrem_lt (by positivity)
    have h2 : (Nat.factorial n : ℝ) * (3 / (Nat.factorial (n + 1) : ℝ)) =
        3 / ((n + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp
    have h3 : (3 : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast (by omega : 3 < n + 1)
    linarith
  have hdvd_q : q.den ∣ Nat.factorial n := Nat.dvd_factorial hq_pos hnq
  obtain ⟨m, hm⟩ := hdvd_q
  have hexp_int : (Nat.factorial n : ℝ) * Real.exp 1 = ((q.num * (m : ℤ)) : ℝ) := by
    rw [← hq]
    have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hcast, hm]
    push_cast
    have hden_ne : (q.den : ℝ) ≠ 0 := by positivity
    field_simp [hden_ne]
  have hsum_int : ∃ S : ℤ, (Nat.factorial n : ℝ) *
      ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ) = (S : ℝ) := by
    refine ⟨∑ k ∈ Finset.range (n + 1), ((Nat.factorial n / Nat.factorial k : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hdvd : Nat.factorial k ∣ Nat.factorial n := Nat.factorial_dvd_factorial hkn
    have hdiv : ((Nat.factorial n / Nat.factorial k : ℕ) : ℝ) =
        (Nat.factorial n : ℝ) / (Nat.factorial k : ℝ) :=
      Nat.cast_div hdvd (by positivity)
    rw [Int.cast_natCast, hdiv, mul_one_div]
  obtain ⟨S, hS⟩ := hsum_int
  let z : ℤ := q.num * (m : ℤ) - S
  have hz_eq : (z : ℝ) = (Nat.factorial n : ℝ) *
      (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) := by
    rw [mul_sub, hexp_int, hS]
    simp [z]
  have hz_pos : (0 : ℤ) < z := by exact_mod_cast (hz_eq ▸ hmul_pos)
  have hz_lt : z < 1 := by exact_mod_cast (hz_eq ▸ hmul_lt_one)
  omega

/-- Definition 7.7 (One step of Newton's method): $x \mapsto x - f(x) / f'(x)$. -/
def newtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / deriv f x

/-- Definition 7.7 (Newton iteration sequence): $x_0$ given, $x_{n+1} = x_n - f(x_n)/f'(x_n)$. -/
def newtonIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => newtonStep f (newtonIter f x₀ n)

/-- Theorem 7.8 (If Newton converges, it converges to a root): if $x_n \to c$, $f$ and $f'$ are
continuous at $c$, and $f'(c) \ne 0$, then $f(c) = 0$. -/
theorem newton_limit_is_root {f : ℝ → ℝ} {x₀ c : ℝ}
    (hlim : Tendsto (newtonIter f x₀) atTop (𝓝 c))
    (hf : ContinuousAt f c) (hf' : ContinuousAt (deriv f) c) (hnez : deriv f c ≠ 0) :
    f c = 0 := by
  have h1 : Tendsto (fun n => newtonIter f x₀ (n + 1)) atTop (𝓝 c) :=
    seq_limit_shift 1 hlim
  have h2 : Tendsto (fun n => newtonIter f x₀ n -
      f (newtonIter f x₀ n) / deriv f (newtonIter f x₀ n)) atTop (𝓝 (c - f c / deriv f c)) :=
    hlim.sub ((hf.tendsto.comp hlim).div (hf'.tendsto.comp hlim) hnez)
  have heq : c = c - f c / deriv f c := tendsto_nhds_unique h1 h2
  have hdiv : f c / deriv f c = 0 := by linarith
  exact (div_eq_zero_iff.mp hdiv).resolve_right hnez

/-- Theorem 7.9 (Convergence of Newton's method): under sign change $f(a) f(b) < 0$ and uniform
bounds $|f'(x)| \ge m > 0$, $|f''(x)| \le M$ on $(a, b)$, there is a closed interval
$I^* = [c - \delta, c + \delta] \subseteq [a, b]$ around the root $c \in (a, b)$ on which
Newton iterates remain in $I^*$, converge to $c$, and satisfy quadratic convergence
$|x_{n+1} - c| \le \frac{M}{2m} |x_n - c|^2$. -/
theorem newton_convergence {f : ℝ → ℝ} {a b m M : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b))
    (hf'_cont : ContinuousOn (deriv f) (Icc a b))
    (hf'_diff : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (hsign : f a * f b < 0)
    (hm : 0 < m) (hM : 0 < M)
    (hlower : ∀ x ∈ Ioo a b, m ≤ |deriv f x|)
    (hupper : ∀ x ∈ Ioo a b, |deriv (deriv f) x| ≤ M) :
    ∃ c ∈ Ioo a b, f c = 0 ∧
      ∃ δ > 0, Icc (c - δ) (c + δ) ⊆ Icc a b ∧
        ∀ x₀ ∈ Icc (c - δ) (c + δ),
          (∀ n, newtonIter f x₀ n ∈ Icc (c - δ) (c + δ)) ∧
          Tendsto (newtonIter f x₀) atTop (𝓝 c) ∧
          ∀ n, |newtonIter f x₀ (n + 1) - c| ≤
            (M / (2 * m)) * |newtonIter f x₀ n - c| ^ 2 := by
  have _ := hf'_cont
  have hL : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a) := by
    rcases mul_neg_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h1, h2⟩
  obtain ⟨c, hc, hfc⟩ := ivt hab.le hf_cont hL
  set δ := min ((c - a) / 2) (min ((b - c) / 2) (m / M))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith [hc.1]) (lt_min (by linarith [hc.2]) (div_pos hm hM))
  have hδ_sub_Ioo : Icc (c - δ) (c + δ) ⊆ Ioo a b := by
    intro x hx
    have h1 : δ ≤ (c - a) / 2 := min_le_left _ _
    have h2 : δ ≤ (b - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by linarith [hx.1, hc.1], by linarith [hx.2, hc.2]⟩
  have hδ_sub : Icc (c - δ) (c + δ) ⊆ Icc a b := hδ_sub_Ioo.trans Ioo_subset_Icc_self
  have hδ_contr : (M / (2 * m)) * δ ≤ 1 / 2 := by
    have hle : δ ≤ m / M := (min_le_right _ _).trans (min_le_right _ _)
    calc (M / (2 * m)) * δ ≤ (M / (2 * m)) * (m / M) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 2 := by field_simp [hm.ne', hM.ne']
  have hquad_step : ∀ x ∈ Icc (c - δ) (c + δ),
      |newtonStep f x - c| ≤ (M / (2 * m)) * |x - c| ^ 2 := by
    intro x hx
    have hx_Ioo : x ∈ Ioo a b := hδ_sub_Ioo hx
    have hfx'_ne : deriv f x ≠ 0 := by
      intro h0
      have := hlower x hx_Ioo
      rw [h0, abs_zero] at this
      linarith
    by_cases hxc : x = c
    · subst hxc
      simp [newtonStep, hfc]
    · have hlt : min x c < max x c := min_lt_max.mpr hxc
      have hsub_Icc : Icc (min x c) (max x c) ⊆ Ioo a b :=
        (Icc_subset_Icc (le_min hx.1 (by linarith)) (max_le hx.2 (by linarith))).trans hδ_sub_Ioo
      have hsub_Ioo : Ioo (min x c) (max x c) ⊆ Ioo a b :=
        Ioo_subset_Icc_self.trans hsub_Icc
      let h : ℝ → ℝ := fun t => f c - f t - deriv f t * (c - t)
      let k : ℝ → ℝ := fun t => (c - t) ^ 2
      have hh_cont : ContinuousOn h (Icc (min x c) (max x c)) := by
        have h1 := hf_diff.continuousOn.mono hsub_Icc
        have h2 := hf'_diff.continuousOn.mono hsub_Icc
        exact (continuousOn_const.sub h1).sub (h2.mul (continuousOn_const.sub continuousOn_id))
      have hk_cont : ContinuousOn k (Icc (min x c) (max x c)) := by fun_prop
      have hh_deriv : ∀ t ∈ Ioo (min x c) (max x c),
          HasDerivAt h (-deriv (deriv f) t * (c - t)) t := by
        intro t ht
        have ht_Ioo : t ∈ Ioo a b := hsub_Ioo ht
        have hft :=
          ((hf_diff t ht_Ioo).differentiableAt (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)).hasDerivAt
        have hf't :=
          ((hf'_diff t ht_Ioo).differentiableAt (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2)).hasDerivAt
        have hct : HasDerivAt (fun y => c - y) (-1) t := (hasDerivAt_id t).const_sub c
        have hraw : HasDerivAt h
            (0 - deriv f t - (deriv (deriv f) t * (c - t) + deriv f t * (-1))) t :=
          ((hasDerivAt_const t (f c)).fun_sub hft).fun_sub (hf't.fun_mul hct)
        exact hraw.congr_deriv (by ring)
      have hk_deriv : ∀ t ∈ Ioo (min x c) (max x c), HasDerivAt k (-2 * (c - t)) t := by
        intro t _
        have hct : HasDerivAt (fun y => c - y) (-1) t := (hasDerivAt_id t).const_sub c
        exact (hct.pow 2).congr_deriv (by ring)
      have hh_diff : DifferentiableOn ℝ h (Ioo (min x c) (max x c)) :=
        fun t ht => (hh_deriv t ht).differentiableAt.differentiableWithinAt
      have hk_diff : DifferentiableOn ℝ k (Ioo (min x c) (max x c)) :=
        fun t ht => (hk_deriv t ht).differentiableAt.differentiableWithinAt
      have hk'_ne : ∀ t ∈ Ioo (min x c) (max x c), deriv k t ≠ 0 := by
        intro t ht
        rw [(hk_deriv t ht).deriv]
        have htc : t ≠ c := by
          rintro rfl
          rcases le_total x t with hxt | htx
          · rw [max_eq_right hxt] at ht; exact lt_irrefl _ ht.2
          · rw [min_eq_right htx] at ht; exact lt_irrefl _ ht.1
        exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr htc.symm)
      obtain ⟨ξ, hξ, hcmvt⟩ := cauchy_mvt hlt hh_cont hk_cont hh_diff hk_diff hk'_ne
      have hξ_Ioo : ξ ∈ Ioo a b := hsub_Ioo hξ
      have hξc_ne : c - ξ ≠ 0 := by
        intro h0
        have heq : ξ = c := (sub_eq_zero.mp h0).symm
        subst heq
        rcases le_total x ξ with hxξ | hξx
        · rw [max_eq_right hxξ] at hξ; exact lt_irrefl _ hξ.2
        · rw [min_eq_right hξx] at hξ; exact lt_irrefl _ hξ.1
      rw [(hh_deriv ξ hξ).deriv, (hk_deriv ξ hξ).deriv] at hcmvt
      have hrhs : (-deriv (deriv f) ξ * (c - ξ)) / (-2 * (c - ξ)) = deriv (deriv f) ξ / 2 := by
        field_simp [hξc_ne]
      rw [hrhs] at hcmvt
      have hhc : h c = 0 := by simp [h]
      have hkc : k c = 0 := by simp [k]
      have hratio : h x / k x = deriv (deriv f) ξ / 2 := by
        rcases lt_or_gt_of_ne hxc with hxlt | hxgt
        · rw [min_eq_left hxlt.le, max_eq_right hxlt.le, hhc, hkc, zero_sub, zero_sub,
            neg_div_neg_eq] at hcmvt
          exact hcmvt
        · rw [min_eq_right hxgt.le, max_eq_left hxgt.le, hhc, hkc, sub_zero, sub_zero] at hcmvt
          exact hcmvt
      have hcx_sq_ne : (c - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hxc))
      have hhx_eq : -f x - deriv f x * (c - x) = (deriv (deriv f) ξ / 2) * (c - x) ^ 2 := by
        have h1 := (div_eq_iff hcx_sq_ne).mp hratio
        simpa [h, k, hfc] using h1
      have hstep_eq : newtonStep f x - c =
          (deriv (deriv f) ξ / (2 * deriv f x)) * (x - c) ^ 2 := by
        simp only [newtonStep]
        field_simp [hfx'_ne]
        linarith
      rw [hstep_eq, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have h1 : |deriv (deriv f) ξ| / (2 * |deriv f x|) ≤ M / (2 * m) := by
        apply div_le_div₀ hM.le (hupper ξ hξ_Ioo) (by positivity)
        linarith [hlower x hx_Ioo]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  refine ⟨c, hc, hfc, δ, hδ_pos, hδ_sub, fun x₀ hx₀ => ?_⟩
  have hbound : ∀ n, |newtonIter f x₀ n - c| ≤ (1 / 2 : ℝ) ^ n * δ ∧
      newtonIter f x₀ n ∈ Icc (c - δ) (c + δ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, hx₀⟩
      simp only [pow_zero, one_mul, newtonIter]
      exact abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    | succ n ih =>
      obtain ⟨ih_dist, ih_mem⟩ := ih
      have hdist_le_δ : |newtonIter f x₀ n - c| ≤ δ := by
        have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have hstep := hquad_step (newtonIter f x₀ n) ih_mem
      have hnext_dist : |newtonIter f x₀ (n + 1) - c| ≤ (1 / 2 : ℝ) ^ (n + 1) * δ := by
        change |newtonStep f (newtonIter f x₀ n) - c| ≤ _
        calc |newtonStep f (newtonIter f x₀ n) - c|
            ≤ (M / (2 * m)) * |newtonIter f x₀ n - c| ^ 2 := hstep
          _ = ((M / (2 * m)) * |newtonIter f x₀ n - c|) * |newtonIter f x₀ n - c| := by ring
          _ ≤ ((M / (2 * m)) * δ) * |newtonIter f x₀ n - c| := by
              gcongr
          _ ≤ (1 / 2) * |newtonIter f x₀ n - c| := by
              gcongr
          _ ≤ (1 / 2) * ((1 / 2) ^ n * δ) := by
              gcongr
          _ = (1 / 2) ^ (n + 1) * δ := by rw [pow_succ']; ring
      have hnext_mem : newtonIter f x₀ (n + 1) ∈ Icc (c - δ) (c + δ) := by
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hle : |newtonIter f x₀ (n + 1) - c| ≤ δ := by nlinarith
        exact ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
      exact ⟨hnext_dist, hnext_mem⟩
  refine ⟨fun n => (hbound n).2, ?_, fun n => hquad_step (newtonIter f x₀ n) (hbound n).2⟩
  have hzero : Tendsto (fun n => |newtonIter f x₀ n - c|) atTop (𝓝 0) := by
    have htop : Tendsto (fun n => (1 / 2 : ℝ) ^ n * δ) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const δ
    exact seq_squeeze (fun n => abs_nonneg _) (fun n => (hbound n).1) tendsto_const_nhds htop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hzero

end MATH147

end
