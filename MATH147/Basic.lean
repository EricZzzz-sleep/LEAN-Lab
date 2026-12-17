import Mathlib

/-!
# MATH 147

Results from the MATH 147 lecture notes, stated as Lean theorems.
Proofs are intentionally left as `sorry`; only the statements are recorded here.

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
    IsLUB S α ↔ ∀ ε > 0, ∃ y ∈ S, α - ε < y := by sorry


/-- Definition 2.5 (Least Upper Bound Principle / Completeness Axiom): every nonempty subset of
$\mathbb{R}$ that is bounded above has a supremum in $\mathbb{R}$. -/
theorem lubp {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddAbove S) :
    ∃ α : ℝ, IsLUB S α := sorry

/-- Theorem 2.6 (Infimum exists): if $S \ne \emptyset$ is bounded below, then $\inf S$ exists
and $\inf S = -\sup(-S)$. -/
theorem exists_isGLB_and_eq_neg_sSup {S : Set ℝ} (hS : S.Nonempty) (hbdd : BddBelow S) :
    (∃ β : ℝ, IsGLB S β) ∧ sInf S = -sSup (-S) := sorry

/-- Theorem 2.7 (Archimedean Property): $\mathbb{N}$ is not bounded above in $\mathbb{R}$. -/
theorem archimedean_nat_unbounded : ¬ BddAbove (range ((↑) : ℕ → ℝ)) := sorry

/-- Theorem 2.8(a): for every $x \in \mathbb{R}$, there is $n \in \mathbb{N}$ with $n > x$. -/
theorem archimedean_exists_nat_gt (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) := sorry

/-- Theorem 2.8(b): if $x > 0$ and $y \in \mathbb{R}$, there is $n \in \mathbb{N}$ with
$n x > y$. -/
theorem archimedean_exists_nat_mul_gt {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ n : ℕ, y < (n : ℝ) * x := sorry

/-- Theorem 2.8(c): for every $\varepsilon > 0$, there is $N \in \mathbb{N}$ ($N \ge 1$) with
$1/N < \varepsilon$. -/
theorem archimedean_exists_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) < ε := sorry

/-- Theorem 2.9 ($\sqrt{2}$ exists): there is a unique $\alpha > 0$ with $\alpha^2 = 2$. -/
theorem exists_unique_sqrt_two : ∃! α : ℝ, 0 < α ∧ α ^ 2 = 2 := sorry

/-- Theorem 2.9 (Remark): for every $a > 0$, there is a unique $\alpha > 0$ with
$\alpha^2 = a$. -/
theorem exists_unique_sqrt {a : ℝ} (ha : 0 < a) : ∃! α : ℝ, 0 < α ∧ α ^ 2 = a := sorry

/-- Theorem 2.10 (Density of $\mathbb{Q}$): if $x < y$ are real, there is $r \in \mathbb{Q}$
with $x < r < y$. -/
theorem dense_rat {x y : ℝ} (h : x < y) :
    ∃ r : ℚ, x < (r : ℝ) ∧ (r : ℝ) < y := sorry

/-- Theorem 2.11(a): there are infinitely many rationals between any $x < y$. -/
theorem infinitely_many_rat_between {x y : ℝ} (h : x < y) :
    {r : ℚ | x < (r : ℝ) ∧ (r : ℝ) < y}.Infinite := sorry

/-- Theorem 2.11(b) (Density of irrationals): if $x < y$ are real, there is $w \notin \mathbb{Q}$
with $x < w < y$. -/
theorem dense_irrat {x y : ℝ} (h : x < y) :
    ∃ w : ℝ, Irrational w ∧ x < w ∧ w < y := sorry


end MATH147

end
