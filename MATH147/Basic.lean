import Mathlib

/-!
# MATH 147 — Class notes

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
  -- let r = p/q for contradiction
  set p := r.num with hp
  set q := r.den with hq
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  -- From (p / q)² = 2 we get p² = 2q².
  have key : p ^ 2 = 2 * (q : ℤ) ^ 2 := by
    have h : ((p : ℚ) / q) ^ 2 = 2 := by rw [hp, hq, Rat.num_div_den]; exact hr
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq0)] at h
    exact_mod_cast h
  -- So 2 ∣ p², hence 2 ∣ p (2 is prime). Write p = 2k.
  have h2p : (2 : ℤ) ∣ p := Int.prime_two.dvd_of_dvd_pow ⟨(q : ℤ) ^ 2, key⟩
  obtain ⟨k, hk⟩ := h2p
  -- Then 4k² = 2q², i.e. q² = 2k², so 2 ∣ q² and hence 2 ∣ q.
  have key2 : (q : ℤ) ^ 2 = 2 * k ^ 2 := by rw [hk] at key; linarith
  have h2q : (2 : ℤ) ∣ (q : ℤ) := Int.prime_two.dvd_of_dvd_pow ⟨k ^ 2, key2⟩
  -- But then 2 divides both p and q, contradicting that p / q is in lowest terms.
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
    exact hk
    exact ih


/-- Theorem 1.3 (Principle of Mathematical Induction, PMI): set form on $\{1, 2, \dots\}$. -/
theorem pmi_set (S : Set ℕ) (h1 : 1 ∈ S) (hstep : ∀ k ≥ 1, k ∈ S → k + 1 ∈ S) :
    {n : ℕ | 1 ≤ n} ⊆ S := by
  intro n hn
  exact pmi (fun k => k ∈ S) h1 hstep n hn

/-- Theorem 1.4 (Well-Ordering Principle, WOP): every nonempty subset of $\mathbb{N}$ has a
smallest element. -/
theorem wop (S : Set ℕ) (hS : S.Nonempty) : ∃ m ∈ S, ∀ n ∈ S, m ≤ n := sorry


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
theorem reverse_triangle_ineq (x y : ℝ) : |(|x| - |y|)| ≤ |x - y| := sorry


/-- Theorem 1.10(c) (Finite triangle inequality): for all $x_1, \dots, x_n \in \mathbb{R}$,
$|x_1 + \dots + x_n| \le |x_1| + \dots + |x_n|$. -/
theorem fin_sum_triangle_ineq (n : ℕ) (x : Fin n → ℝ) :
    |∑ i, x i| ≤ ∑ i, |x i| := sorry

/-- Section 1.5 (Bernoulli's inequality): for $x > -1$ and $n \in \mathbb{N}$,
$(1 + x)^n \ge 1 + n x$. -/
theorem bernoulli_ineq {x : ℝ} (hx : -1 < x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := sorry

/-! ## Chapter 2: Completeness: sup, inf, Archimedes, density -/

/-- Theorem 2.3 (Uniqueness of supremum): a set has at most one supremum. -/
theorem isLUB_unique {S : Set ℝ} {α α' : ℝ} (h₁ : IsLUB S α) (h₂ : IsLUB S α') :
    α = α' := sorry

/-- Theorem 2.4 ($\varepsilon$-characterization of $\sup$): if $\alpha$ is an upper bound of
$S \ne \emptyset$, then $\alpha = \sup S \iff \forall \varepsilon > 0, \exists y \in S,
\alpha - \varepsilon < y$. -/
theorem isLUB_iff_eps {S : Set ℝ} {α : ℝ} (hS : S.Nonempty) (hα : α ∈ upperBounds S) :
    IsLUB S α ↔ ∀ ε > 0, ∃ y ∈ S, α - ε < y := sorry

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

/-! ## Chapter 3: Sequences -/

/-- Definition 3.4 (Bounded sequence): $(a_n)$ is bounded if $\exists B > 0$ with $|a_n| \le B$
for all $n$. -/
def IsBoundedSeq (a : ℕ → ℝ) : Prop :=
  ∃ B > 0, ∀ n : ℕ, |a n| ≤ B

/-- Theorem 3.2 (Uniqueness of limits): if $a_n \to L_1$ and $a_n \to L_2$, then $L_1 = L_2$. -/
theorem seq_limit_unique {a : ℕ → ℝ} {L₁ L₂ : ℝ}
    (h₁ : Tendsto a atTop (𝓝 L₁)) (h₂ : Tendsto a atTop (𝓝 L₂)) : L₁ = L₂ := sorry

/-- Theorem 3.5 (Convergent $\Rightarrow$ bounded): every convergent sequence is bounded. -/
theorem convergent_isBoundedSeq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    IsBoundedSeq a := sorry

/-- Theorem 3.7(1a) (Limit law, scalar multiple): if $a_n \to L$, then $c a_n \to c L$. -/
theorem seq_limit_const_mul {a : ℕ → ℝ} {L : ℝ} (c : ℝ)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n ↦ c * a n) atTop (𝓝 (c * L)) := sorry

/-- Theorem 3.7(1b) (Limit law, sum): if $a_n \to L$ and $b_n \to M$, then
$a_n + b_n \to L + M$. -/
theorem seq_limit_add {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n ↦ a n + b n) atTop (𝓝 (L + M)) := sorry

/-- Theorem 3.7(1c) (Limit law, difference): if $a_n \to L$ and $b_n \to M$, then
$a_n - b_n \to L - M$. -/
theorem seq_limit_sub {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n ↦ a n - b n) atTop (𝓝 (L - M)) := sorry

/-- Theorem 3.7(2) (Limit law, product): if $a_n \to L$ and $b_n \to M$, then
$a_n b_n \to L M$. -/
theorem seq_limit_mul {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M)) :
    Tendsto (fun n ↦ a n * b n) atTop (𝓝 (L * M)) := sorry

/-- Theorem 3.7(3) (Limit law, quotient): if $a_n \to L$, $b_n \to M \ne 0$, and $b_n \ne 0$,
then $a_n / b_n \to L / M$. -/
theorem seq_limit_div {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M))
    (hM : M ≠ 0) (hb0 : ∀ n, b n ≠ 0) :
    Tendsto (fun n ↦ a n / b n) atTop (𝓝 (L / M)) := sorry

/-- Theorem 3.7(4a) (Limit law, $k$-th root): if $a_n \to L$, $a_n \ge 0$, and $k \ge 1$, then
$a_n^{1/k} \to L^{1/k}$. -/
theorem seq_limit_root {a : ℕ → ℝ} {L : ℝ} {k : ℕ}
    (ha : Tendsto a atTop (𝓝 L)) (hnn : ∀ n, 0 ≤ a n) (hk : 0 < k) :
    Tendsto (fun n ↦ (a n) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 (L ^ ((1 : ℝ) / (k : ℝ)))) := sorry

/-- Theorem 3.7(4b) (Limit law, tail shift): if $a_n \to L$, then $a_{n+k} \to L$ for every
fixed $k \in \mathbb{N}$. -/
theorem seq_limit_shift {a : ℕ → ℝ} {L : ℝ} (k : ℕ)
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n ↦ a (n + k)) atTop (𝓝 L) := sorry

/-- Theorem 3.7 (Infinite product law): if $a_n \to +\infty$ and $b_n \to M > 0$, then
$a_n b_n \to +\infty$. -/
theorem seq_limit_atTop_mul_pos {a b : ℕ → ℝ} {M : ℝ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop (𝓝 M)) (hM : 0 < M) :
    Tendsto (fun n ↦ a n * b n) atTop atTop := sorry

/-- Theorem 3.8(i) (Order Limit Theorem): if $a_n \to L$ and $a_n \ge 0$ for all $n$, then
$L \ge 0$. -/
theorem order_limit_nonneg {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hnn : ∀ n, 0 ≤ a n) : 0 ≤ L := sorry

/-- Theorem 3.8(ii) (Order Limit Theorem): if $a_n \to L$, $b_n \to M$, and $a_n \le b_n$ for
all $n$, then $L \le M$. -/
theorem order_limit_le {a b : ℕ → ℝ} {L M : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) (hb : Tendsto b atTop (𝓝 M))
    (hle : ∀ n, a n ≤ b n) : L ≤ M := sorry

/-- Theorem 3.9 (Squeeze Theorem): if $a_n \le b_n \le c_n$ for all $n$ and $a_n \to L$,
$c_n \to L$, then $b_n \to L$. -/
theorem seq_squeeze {a b c : ℕ → ℝ} {L : ℝ}
    (hab : ∀ n, a n ≤ b n) (hbc : ∀ n, b n ≤ c n)
    (ha : Tendsto a atTop (𝓝 L)) (hc : Tendsto c atTop (𝓝 L)) :
    Tendsto b atTop (𝓝 L) := sorry

/-- Theorem 3.11(a) (Monotone Convergence Theorem, MCT — increasing): if $(a_n)$ is increasing
and bounded above, then it converges to $\sup \{a_n : n \in \mathbb{N}\}$. -/
theorem mct_increasing {a : ℕ → ℝ} (hmono : Monotone a) (hbdd : BddAbove (range a)) :
    Tendsto a atTop (𝓝 (sSup (range a))) := sorry

/-- Theorem 3.11(b) (Monotone Convergence Theorem, MCT — decreasing): if $(a_n)$ is decreasing
and bounded below, then it converges to $\inf \{a_n : n \in \mathbb{N}\}$. -/
theorem mct_decreasing {a : ℕ → ℝ} (hanti : Antitone a) (hbdd : BddBelow (range a)) :
    Tendsto a atTop (𝓝 (sInf (range a))) := sorry

/-- Theorem 3.13(a): for a strictly increasing index sequence $n_k$, $n_k \ge k$ for all $k$. -/
theorem subseq_index_ge {φ : ℕ → ℕ} (hφ : StrictMono φ) (k : ℕ) : k ≤ φ k := sorry

/-- Theorem 3.13(b): if $a_n \to L$, then every subsequence $a_{n_k} \to L$. -/
theorem tendsto_subseq {a : ℕ → ℝ} {L : ℝ} {φ : ℕ → ℕ}
    (ha : Tendsto a atTop (𝓝 L)) (hφ : StrictMono φ) :
    Tendsto (a ∘ φ) atTop (𝓝 L) := sorry

/-- Theorem 3.14 (Divergence criterion): if $(a_n)$ has two subsequences converging to different
limits, then $(a_n)$ diverges. -/
theorem divergence_criterion {a : ℕ → ℝ} {φ ψ : ℕ → ℕ} {L₁ L₂ : ℝ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (h₁ : Tendsto (a ∘ φ) atTop (𝓝 L₁)) (h₂ : Tendsto (a ∘ ψ) atTop (𝓝 L₂))
    (hne : L₁ ≠ L₂) : ¬ ∃ L : ℝ, Tendsto a atTop (𝓝 L) := sorry

/-- Theorem 3.15 (Bolzano–Weierstrass, BW): every bounded sequence of real numbers has a
convergent subsequence. -/
theorem bolzano_weierstrass {a : ℕ → ℝ} (hbdd : IsBoundedSeq a) :
    ∃ (φ : ℕ → ℕ) (L : ℝ), StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L) := sorry

/-- Theorem 3.16 (Monotone subsequence lemma): every sequence has a monotone subsequence. -/
theorem monotone_subseq (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (a ∘ φ) ∨ Antitone (a ∘ φ)) := sorry

/-- Definition 3.17 (Tail supremum): $v_n = \sup \{a_k : k \ge n\}$. -/
def tailSup (a : ℕ → ℝ) (n : ℕ) : ℝ := sSup (a '' Ici n)

/-- Definition 3.17 (Tail infimum): $u_n = \inf \{a_k : k \ge n\}$. -/
def tailInf (a : ℕ → ℝ) (n : ℕ) : ℝ := sInf (a '' Ici n)

/-- Theorem 3.18(a): for a bounded sequence $(a_n)$, $\liminf a_n$ and $\limsup a_n$ both exist
and satisfy $\liminf a_n \le \limsup a_n$. -/
theorem liminf_le_limsup_exists {a : ℕ → ℝ} (hbdd : IsBoundedSeq a) :
    ∃ u v : ℝ, Tendsto (tailInf a) atTop (𝓝 u) ∧ Tendsto (tailSup a) atTop (𝓝 v) ∧
      u ≤ v := sorry

/-- Theorem 3.18(b): a bounded sequence $(a_n)$ converges to $L$ iff
$\liminf a_n = \limsup a_n = L$. -/
theorem tendsto_iff_liminf_eq_limsup {a : ℕ → ℝ} (hbdd : IsBoundedSeq a) (L : ℝ) :
    Tendsto a atTop (𝓝 L) ↔
      Tendsto (tailInf a) atTop (𝓝 L) ∧ Tendsto (tailSup a) atTop (𝓝 L) := sorry

/-- Theorem 3.20 (Convergent $\Rightarrow$ Cauchy): if $a_n \to L$, then $(a_n)$ is Cauchy. -/
theorem convergent_cauchySeq {a : ℕ → ℝ} {L : ℝ} (h : Tendsto a atTop (𝓝 L)) :
    CauchySeq a := sorry

/-- Section 3.6 (Cauchy completeness / Midterm Q7a): every Cauchy sequence in $\mathbb{R}$
converges. -/
theorem cauchySeq_convergent {a : ℕ → ℝ} (h : CauchySeq a) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) := sorry

/-- Section 3.6 (Cauchy criterion): a real sequence converges iff it is Cauchy. -/
theorem cauchy_criterion (a : ℕ → ℝ) :
    (∃ L : ℝ, Tendsto a atTop (𝓝 L)) ↔ CauchySeq a := sorry

/-! ## Chapter 4: Functions and limits of functions -/

/-- Theorem 4.4 (Sequential characterization of function limits, SC):
$\lim_{x \to a} f(x) = L \iff$ for every sequence $(x_n)$ with $x_n \ne a$ and $x_n \to a$,
$f(x_n) \to L$. -/
theorem limit_iff_sequential {f : ℝ → ℝ} {a L : ℝ} :
    Tendsto f (𝓝[≠] a) (𝓝 L) ↔
      ∀ x : ℕ → ℝ, (∀ n, x n ≠ a) → Tendsto x atTop (𝓝 a) →
        Tendsto (f ∘ x) atTop (𝓝 L) := sorry

/-- Theorem 4.5 (Uniqueness of function limits): a function has at most one limit at $a$. -/
theorem fun_limit_unique {f : ℝ → ℝ} {a L₁ L₂ : ℝ}
    (h₁ : Tendsto f (𝓝[≠] a) (𝓝 L₁)) (h₂ : Tendsto f (𝓝[≠] a) (𝓝 L₂)) :
    L₁ = L₂ := sorry

/-- Theorem 4.6 (Functions equal near $a$): if $f(x) = g(x)$ for all $x \ne a$ in an open
interval around $a$ and $\lim_{x \to a} f = L$, then $\lim_{x \to a} g = L$. -/
theorem limit_congr_near {f g : ℝ → ℝ} {a L : ℝ}
    (heq : ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f x = g x)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    Tendsto g (𝓝[≠] a) (𝓝 L) := sorry

/-- Theorem 4.7(a) (Function limit law, sum): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M$, then $\lim_{x \to a} (f + g) = L + M$. -/
theorem fun_limit_add {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x ↦ f x + g x) (𝓝[≠] a) (𝓝 (L + M)) := sorry

/-- Theorem 4.7(b) (Function limit law, difference): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M$, then $\lim_{x \to a} (f - g) = L - M$. -/
theorem fun_limit_sub {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x ↦ f x - g x) (𝓝[≠] a) (𝓝 (L - M)) := sorry

/-- Theorem 4.7(c) (Function limit law, scalar multiple): if $\lim_{x \to a} f = L$, then
$\lim_{x \to a} c f = c L$. -/
theorem fun_limit_const_mul {f : ℝ → ℝ} {a L : ℝ} (c : ℝ)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) :
    Tendsto (fun x ↦ c * f x) (𝓝[≠] a) (𝓝 (c * L)) := sorry

/-- Theorem 4.7(d) (Function limit law, product): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M$, then $\lim_{x \to a} f g = L M$. -/
theorem fun_limit_mul {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) :
    Tendsto (fun x ↦ f x * g x) (𝓝[≠] a) (𝓝 (L * M)) := sorry

/-- Theorem 4.7(e) (Function limit law, quotient): if $\lim_{x \to a} f = L$ and
$\lim_{x \to a} g = M \ne 0$, then $\lim_{x \to a} f / g = L / M$. -/
theorem fun_limit_div {f g : ℝ → ℝ} {a L M : ℝ}
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hg : Tendsto g (𝓝[≠] a) (𝓝 M)) (hM : M ≠ 0) :
    Tendsto (fun x ↦ f x / g x) (𝓝[≠] a) (𝓝 (L / M)) := sorry

/-- Theorem 4.7(f) (Squeeze Theorem for functions): if $f \le g \le h$ near $a$ ($x \ne a$)
and $f, h \to L$ as $x \to a$, then $g \to L$ as $x \to a$. -/
theorem fun_squeeze {f g h : ℝ → ℝ} {a L : ℝ}
    (hbound : ∃ δ > 0, ∀ x, 0 < |x - a| → |x - a| < δ → f x ≤ g x ∧ g x ≤ h x)
    (hf : Tendsto f (𝓝[≠] a) (𝓝 L)) (hh : Tendsto h (𝓝[≠] a) (𝓝 L)) :
    Tendsto g (𝓝[≠] a) (𝓝 L) := sorry

/-- Theorem 4.9 (Two-sided vs. one-sided limits):
$\lim_{x \to a} f = L \iff \lim_{x \to a^+} f = L \text{ and } \lim_{x \to a^-} f = L$. -/
theorem limit_iff_one_sided {f : ℝ → ℝ} {a L : ℝ} :
    Tendsto f (𝓝[≠] a) (𝓝 L) ↔
      Tendsto f (𝓝[>] a) (𝓝 L) ∧ Tendsto f (𝓝[<] a) (𝓝 L) := sorry

/-- Theorem 4.10(a) (Fundamental trig limit): $\lim_{\theta \to 0} \frac{\sin \theta}{\theta}
= 1$. -/
theorem tendsto_sin_div_zero :
    Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[≠] 0) (𝓝 1) := sorry

/-- Theorem 4.10(b) (Fundamental trig limit): $\lim_{\theta \to 0} \cos \theta = 1$. -/
theorem tendsto_cos_zero :
    Tendsto (fun θ : ℝ ↦ Real.cos θ) (𝓝[≠] 0) (𝓝 1) := sorry

/-- Theorem 4.10(c) (Fundamental trig limit):
$\lim_{\theta \to 0} \frac{1 - \cos \theta}{\theta} = 0$. -/
theorem tendsto_one_sub_cos_div_zero :
    Tendsto (fun θ : ℝ ↦ (1 - Real.cos θ) / θ) (𝓝[≠] 0) (𝓝 0) := sorry

/-- Theorem 4.12 (Logs grow slowly): $\lim_{x \to \infty} \frac{\ln x}{x} = 0$. -/
theorem tendsto_log_div_id_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := sorry

/-! ## Chapter 5: Continuity -/

/-- Theorem 5.2 (Sequential continuity): $f$ is continuous at $a \iff$ for every sequence
$x_n \to a$, $f(x_n) \to f(a)$. -/
theorem continuousAt_iff_sequential {f : ℝ → ℝ} {a : ℝ} :
    ContinuousAt f a ↔
      ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 (f a)) := sorry

/-- Theorem 5.4 (Definition of Thomae's function): $T(0) = 1$, $T(p/q) = 1/q$ for $p/q$ in
lowest terms with $q \in \mathbb{N}$, and $T(x) = 0$ for $x \notin \mathbb{Q}$. -/
def thomae (x : ℝ) : ℝ :=
  open Classical in
  if h : ∃ q : ℚ, (q : ℝ) = x then
    (1 : ℝ) / (h.choose.den : ℝ)
  else
    0

/-- Theorem 5.4(a) (Thomae's function): $T$ is discontinuous at every rational. -/
theorem thomae_not_continuousAt_rat (q : ℚ) :
    ¬ ContinuousAt thomae (q : ℝ) := sorry

/-- Theorem 5.4(b) (Thomae's function): $T$ is continuous at every irrational. -/
theorem thomae_continuousAt_irrat {x : ℝ} (hx : Irrational x) :
    ContinuousAt thomae x := sorry

/-- Theorem 5.5(a) (Continuity of sum): if $f, g$ are continuous at $a$, so is $f + g$. -/
theorem continuousAt_add_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x ↦ f x + g x) a := sorry

/-- Theorem 5.5(b) (Continuity of difference): if $f, g$ are continuous at $a$, so is
$f - g$. -/
theorem continuousAt_sub_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x ↦ f x - g x) a := sorry

/-- Theorem 5.5(c) (Continuity of scalar multiple): if $f$ is continuous at $a$, so is
$c f$. -/
theorem continuousAt_const_mul_real {f : ℝ → ℝ} {a : ℝ} (c : ℝ)
    (hf : ContinuousAt f a) :
    ContinuousAt (fun x ↦ c * f x) a := sorry

/-- Theorem 5.5(d) (Continuity of product): if $f, g$ are continuous at $a$, so is $f g$. -/
theorem continuousAt_mul_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) :
    ContinuousAt (fun x ↦ f x * g x) a := sorry

/-- Theorem 5.5(e) (Continuity of quotient): if $f, g$ are continuous at $a$ and $g(a) \ne 0$,
then $f / g$ is continuous at $a$. -/
theorem continuousAt_div_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (hga : g a ≠ 0) :
    ContinuousAt (fun x ↦ f x / g x) a := sorry

/-- Theorem 5.5(f) (Continuity of composition): if $f$ is continuous at $a$ and $g$ is
continuous at $f(a)$, then $g \circ f$ is continuous at $a$. -/
theorem continuousAt_comp_real {f g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousAt f a) (hg : ContinuousAt g (f a)) :
    ContinuousAt (g ∘ f) a := sorry

/-- Definition 5.6 (Bounded function): $f$ is bounded on $E$ if $\exists B > 0$ with
$|f(x)| \le B$ for all $x \in E$. -/
def IsBoundedOn (f : ℝ → ℝ) (E : Set ℝ) : Prop :=
  ∃ B > 0, ∀ x ∈ E, |f x| ≤ B

/-- Theorem 5.7(i) (Extreme Value Theorem, EVT — boundedness): if $f$ is continuous on $[a, b]$,
then $f$ is bounded on $[a, b]$. -/
theorem evt_bounded {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    IsBoundedOn f (Icc a b) := sorry

/-- Theorem 5.7(ii) (Extreme Value Theorem, EVT — attainment): if $f$ is continuous on $[a, b]$
($a \le b$), then there exist $c, d \in [a, b]$ with $f(d) \le f(x) \le f(c)$ for all
$x \in [a, b]$. -/
theorem evt_attains {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc a b, ∀ x ∈ Icc a b, f d ≤ f x ∧ f x ≤ f c := sorry

/-- Theorem 5.8 (Intermediate Value Theorem, IVT): if $f$ is continuous on $[a, b]$ and $L$
lies strictly between $f(a)$ and $f(b)$, then there exists $c \in (a, b)$ with $f(c) = L$. -/
theorem ivt {f : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hL : (f a < L ∧ L < f b) ∨ (f b < L ∧ L < f a)) :
    ∃ c ∈ Ioo a b, f c = L := sorry

/-- Theorem 5.9 (Fixed Point Theorem): if $f : [a, b] \to [a, b]$ is continuous ($a \le b$),
then $f(p) = p$ for some $p \in [a, b]$. -/
theorem fixed_point {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    ∃ p ∈ Icc a b, f p = p := sorry

/-- Theorem 5.10 (Continuous + injective $\Rightarrow$ strictly monotone): if $f$ is continuous
and injective on $[a, b]$, then $f$ is strictly increasing or strictly decreasing on $[a, b]$. -/
theorem continuousOn_injOn_strictMono_or_strictAnti {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b)) :
    StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b) := sorry

/-- Theorem 5.11 (Continuous inverse): if $f : [a, b] \to \mathbb{R}$ is continuous and
injective with inverse $g$ on $J = f([a, b])$, then $g$ is continuous on $J$, and strictly
increasing (resp. decreasing) if $f$ is. -/
theorem continuous_inverse {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hinj : InjOn f (Icc a b))
    (hinv : LeftInvOn g f (Icc a b)) :
    ContinuousOn g (f '' Icc a b) ∧
      (StrictMonoOn f (Icc a b) → StrictMonoOn g (f '' Icc a b)) ∧
      (StrictAntiOn f (Icc a b) → StrictAntiOn g (f '' Icc a b)) := sorry

/-- Theorem 5.13 (Heine–Cantor): if $f$ is continuous on $[a, b]$, then $f$ is uniformly
continuous on $[a, b]$. -/
theorem heine_cantor {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := sorry

/-! ## Chapter 6: Differentiation -/

/-- Theorem 6.2 (Differentiable $\Rightarrow$ continuous): if $f$ is differentiable at $a$, then
$f$ is continuous at $a$. -/
theorem differentiableAt_continuousAt_real {f : ℝ → ℝ} {a : ℝ}
    (hf : DifferentiableAt ℝ f a) : ContinuousAt f a := sorry

/-- Theorem 6.3(a) (Linearity of the derivative): if $f, g$ are differentiable at $x$, then
$(\alpha f + \beta g)'(x) = \alpha f'(x) + \beta g'(x)$. -/
theorem deriv_linear_comb {f g : ℝ → ℝ} {α β x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ α * f t + β * g t) (α * deriv f x + β * deriv g x) x := sorry

/-- Theorem 6.3(b) (Product rule): if $f, g$ are differentiable at $x$, then
$(f g)'(x) = f'(x) g(x) + f(x) g'(x)$. -/
theorem deriv_product_rule {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t ↦ f t * g t) (deriv f x * g x + f x * deriv g x) x := sorry

/-- Theorem 6.3(c) (Quotient rule): if $f, g$ are differentiable at $x$ and $g(x) \ne 0$, then
$(f / g)'(x) = \frac{f'(x) g(x) - f(x) g'(x)}{g(x)^2}$. -/
theorem deriv_quotient_rule {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) :
    HasDerivAt (fun t ↦ f t / g t)
      ((deriv f x * g x - f x * deriv g x) / (g x) ^ 2) x := sorry

/-- Theorem 6.4(a) (Carathéodory characterization): $f$ is differentiable at $c \iff$ there is
a function $\varphi$, continuous at $c$, with $f(x) - f(c) = \varphi(x)(x - c)$ for all $x$
near $c$. -/
theorem caratheodory_iff {f : ℝ → ℝ} {c : ℝ} :
    DifferentiableAt ℝ f c ↔
      ∃ φ : ℝ → ℝ, ContinuousAt φ c ∧
        ∃ δ > 0, ∀ x, |x - c| < δ → f x - f c = φ x * (x - c) := sorry

/-- Theorem 6.4(b) (Carathéodory characterization — derivative value): in Theorem 6.4,
$\varphi(c) = f'(c)$. -/
theorem caratheodory_deriv {f φ : ℝ → ℝ} {c : ℝ}
    (hφ : ContinuousAt φ c)
    (heq : ∃ δ > 0, ∀ x, |x - c| < δ → f x - f c = φ x * (x - c)) :
    HasDerivAt f (φ c) c := sorry

/-- Theorem 6.5 (Chain rule): if $f$ is differentiable at $x_0$ and $g$ is differentiable at
$f(x_0)$, then $(g \circ f)'(x_0) = g'(f(x_0)) f'(x_0)$. -/
theorem chain_rule {f g : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g (f x₀)) :
    HasDerivAt (g ∘ f) (deriv g (f x₀) * deriv f x₀) x₀ := sorry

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
    HasDerivAt g (1 / deriv f x₀) (f x₀) := sorry

/-- Theorem 6.8 (Fermat's Theorem): if $c \in (a, b)$ is a local extremum of $f$ and $f'(c)$
exists, then $f'(c) = 0$. -/
theorem fermat {f : ℝ → ℝ} {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hextr : IsLocalExtr f c) (hdiff : DifferentiableAt ℝ f c) :
    deriv f c = 0 := sorry

/-- Theorem 6.9 (Rolle's Theorem): if $f$ is continuous on $[a, b]$, differentiable on $(a, b)$,
and $f(a) = f(b)$, then $f'(c) = 0$ for some $c \in (a, b)$. -/
theorem rolle {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (heq : f a = f b) :
    ∃ c ∈ Ioo a b, deriv f c = 0 := sorry

/-- Theorem 6.10 (Mean Value Theorem, MVT): if $f$ is continuous on $[a, b]$ and differentiable
on $(a, b)$, then $f'(c) = \frac{f(b) - f(a)}{b - a}$ for some $c \in (a, b)$. -/
theorem mvt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    ∃ c ∈ Ioo a b, deriv f c = (f b - f a) / (b - a) := sorry

/-- Theorem 6.11(a) (Consequence of MVT — zero derivative): if $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and $f' = 0$ on $(a, b)$, then $f$ is constant on $[a, b]$. -/
theorem deriv_eq_zero_const {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hzero : ∀ x ∈ Ioo a b, deriv f x = 0) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, f x = C := sorry

/-- Theorem 6.11(b) (Consequence of MVT — equal derivatives): if $f, g$ are continuous on
$[a, b]$, differentiable on $(a, b)$, and $f' = g'$ on $(a, b)$, then $f = g + C$ on $[a, b]$
for a constant $C$. -/
theorem deriv_eq_const_diff {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (heq : ∀ x ∈ Ioo a b, deriv f x = deriv g x) :
    ∃ C : ℝ, ∀ x ∈ Icc a b, f x = g x + C := sorry

/-- Theorem 6.11(c) (Consequence of MVT — exponential ODE): if $f' = f$ on $\mathbb{R}$, then
$f(x) = C e^x$ for a constant $C$. -/
theorem deriv_eq_self_exp {f : ℝ → ℝ}
    (hdiff : Differentiable ℝ f) (hode : ∀ x, deriv f x = f x) :
    ∃ C : ℝ, ∀ x, f x = C * Real.exp x := sorry

/-- Theorem 6.12(a) (Increasing Function Theorem): if $f$ is continuous on $[a, b]$ and
differentiable on $(a, b)$, then $f$ is increasing on $[a, b] \iff f'(x) \ge 0$ for all
$x \in (a, b)$. -/
theorem monotoneOn_iff_deriv_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b)) :
    MonotoneOn f (Icc a b) ↔ ∀ x ∈ Ioo a b, 0 ≤ deriv f x := sorry

/-- Theorem 6.12(b) (Increasing Function Theorem — strict): if $f$ is continuous on $[a, b]$,
differentiable on $(a, b)$, and $f'(x) > 0$ on $(a, b)$, then $f$ is strictly increasing on
$[a, b]$. -/
theorem strictMonoOn_of_deriv_pos {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : DifferentiableOn ℝ f (Ioo a b))
    (hpos : ∀ x ∈ Ioo a b, 0 < deriv f x) :
    StrictMonoOn f (Icc a b) := sorry

/-- Theorem 6.13(a) (First Derivative Test — local max): if $f$ is continuous on
$(c - \delta, c + \delta)$ and differentiable there except possibly at $c$, with $f' \ge 0$ on
$(c - \delta, c)$ and $f' \le 0$ on $(c, c + \delta)$, then $c$ is a local max. -/
theorem first_deriv_test_max {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Ioo (c - δ) (c + δ)))
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ) \ {c}))
    (hleft : ∀ x ∈ Ioo (c - δ) c, 0 ≤ deriv f x)
    (hright : ∀ x ∈ Ioo c (c + δ), deriv f x ≤ 0) :
    IsLocalMax f c := sorry

/-- Theorem 6.13(b) (First Derivative Test — local min): if $f$ is continuous on
$(c - \delta, c + \delta)$ and differentiable there except possibly at $c$, with $f' \le 0$ on
$(c - \delta, c)$ and $f' \ge 0$ on $(c, c + \delta)$, then $c$ is a local min. -/
theorem first_deriv_test_min {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hcont : ContinuousOn f (Ioo (c - δ) (c + δ)))
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ) \ {c}))
    (hleft : ∀ x ∈ Ioo (c - δ) c, deriv f x ≤ 0)
    (hright : ∀ x ∈ Ioo c (c + δ), 0 ≤ deriv f x) :
    IsLocalMin f c := sorry

/-- Theorem 6.14(a) (Second Derivative Test — local min): if $f'$ exists near $c$, $f''(c)$
exists, $f'(c) = 0$, and $f''(c) > 0$, then $c$ is a local min. -/
theorem second_deriv_test_min {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ)))
    (hdiff2 : DifferentiableAt ℝ (deriv f) c)
    (hcrit : deriv f c = 0) (hpos : 0 < deriv (deriv f) c) :
    IsLocalMin f c := sorry

/-- Theorem 6.14(b) (Second Derivative Test — local max): if $f'$ exists near $c$, $f''(c)$
exists, $f'(c) = 0$, and $f''(c) < 0$, then $c$ is a local max. -/
theorem second_deriv_test_max {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hdiff : DifferentiableOn ℝ f (Ioo (c - δ) (c + δ)))
    (hdiff2 : DifferentiableAt ℝ (deriv f) c)
    (hcrit : deriv f c = 0) (hneg : deriv (deriv f) c < 0) :
    IsLocalMax f c := sorry

/-- Theorem 6.16 (Slope criterion for convexity): on an interval $I$, $f$ is convex iff for all
$x < z < y$ in $I$, $\frac{f(z)-f(x)}{z-x} \le \frac{f(y)-f(x)}{y-x} \le
\frac{f(y)-f(z)}{y-z}$. -/
theorem convexOn_iff_slope {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I) :
    ConvexOn ℝ I f ↔
      ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ I, x < z → z < y →
        (f z - f x) / (z - x) ≤ (f y - f x) / (y - x) ∧
        (f y - f x) / (y - x) ≤ (f y - f z) / (y - z) := sorry

/-- Theorem 6.17 (Second derivative criterion for convexity): if $f$ is twice differentiable on
an open interval $I$, then $f$ is convex on $I \iff f''(x) \ge 0$ for all $x \in I$. -/
theorem convexOn_iff_second_deriv_nonneg {f : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hdiff : DifferentiableOn ℝ f I) (hdiff2 : DifferentiableOn ℝ (deriv f) I) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, 0 ≤ deriv (deriv f) x := sorry

/-- Theorem 6.18(a) (Jensen's inequality): if $f$ is convex on $I$, $x_1, \dots, x_n \in I$,
$t_1, \dots, t_n \ge 0$ with $\sum t_i = 1$, then $f(\sum t_i x_i) \le \sum t_i f(x_i)$. -/
theorem jensen_ineq {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {n : ℕ} {x t : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (ht : ∀ i, 0 ≤ t i) (hsum : ∑ i, t i = 1) :
    f (∑ i, t i * x i) ≤ ∑ i, t i * f (x i) := sorry

/-- Theorem 6.18(b) (Jensen's inequality — strict equality case): if $f$ is strictly convex on
$I$ and all $t_i > 0$ with $\sum t_i = 1$, equality holds only when $x_1 = \dots = x_n$. -/
theorem jensen_strict_eq {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConvexOn ℝ I f)
    {n : ℕ} {x t : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1)
    (heq : f (∑ i, t i * x i) = ∑ i, t i * f (x i)) :
    ∀ i j : Fin n, x i = x j := sorry

/-- Theorem 6.19 (Cauchy Mean Value Theorem): if $f, g$ are continuous on $[a, b]$,
differentiable on $(a, b)$, and $g'(x) \ne 0$ on $(a, b)$, then there is $c \in (a, b)$ with
$\frac{f(b) - f(a)}{g(b) - g(a)} = \frac{f'(c)}{g'(c)}$. -/
theorem cauchy_mvt {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0) :
    ∃ c ∈ Ioo a b, (f b - f a) / (g b - g a) = deriv f c / deriv g c := sorry

/-- Theorem 6.20 (Simple L'Hôpital): if $f(a) = g(a) = 0$, $f, g$ are differentiable at $a$,
and $g'(a) \ne 0$, then $\lim_{x \to a} \frac{f(x)}{g(x)} = \frac{f'(a)}{g'(a)}$. -/
theorem simple_lhopital {f g : ℝ → ℝ} {a : ℝ}
    (hfa : f a = 0) (hga : g a = 0)
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a)
    (hg' : deriv g a ≠ 0) :
    Tendsto (fun x ↦ f x / g x) (𝓝[≠] a) (𝓝 (deriv f a / deriv g a)) := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to a^+$, finite limit $L$). -/
theorem lhopital_zero_right {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] a) (𝓝 0)) (hg0 : Tendsto g (𝓝[>] a) (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 L) := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to a^+$, limit $+\infty$). -/
theorem lhopital_zero_right_atTop {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[>] a) (𝓝 0)) (hg0 : Tendsto g (𝓝[>] a) (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) atTop) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) atTop := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case II, $\cdot/\pm\infty$, $x \to a^+$, finite limit
$L$). -/
theorem lhopital_infty_right {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hginf : Tendsto g (𝓝[>] a) atTop ∨ Tendsto g (𝓝[>] a) atBot)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[>] a) (𝓝 L) := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to b^-$, finite limit $L$). -/
theorem lhopital_zero_left {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hf0 : Tendsto f (𝓝[<] b) (𝓝 0)) (hg0 : Tendsto g (𝓝[<] b) (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[<] b) (𝓝 L) := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case II, $\cdot/\pm\infty$, $x \to b^-$, finite limit
$L$). -/
theorem lhopital_infty_left {f g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hf : DifferentiableOn ℝ f (Ioo a b)) (hg : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hginf : Tendsto g (𝓝[<] b) atTop ∨ Tendsto g (𝓝[<] b) atBot)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) (𝓝[<] b) (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) (𝓝[<] b) (𝓝 L) := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case I, $0/0$, $x \to +\infty$, finite limit $L$). -/
theorem lhopital_zero_atTop {f g : ℝ → ℝ} {a L : ℝ}
    (hf : DifferentiableOn ℝ f (Ioi a)) (hg : DifferentiableOn ℝ g (Ioi a))
    (hg' : ∀ x ∈ Ioi a, deriv g x ≠ 0)
    (hf0 : Tendsto f atTop (𝓝 0)) (hg0 : Tendsto g atTop (𝓝 0))
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := sorry

/-- Theorem 6.21 (L'Hôpital's Rule — Case II, $\cdot/\pm\infty$, $x \to +\infty$, finite limit
$L$). -/
theorem lhopital_infty_atTop {f g : ℝ → ℝ} {a L : ℝ}
    (hf : DifferentiableOn ℝ f (Ioi a)) (hg : DifferentiableOn ℝ g (Ioi a))
    (hg' : ∀ x ∈ Ioi a, deriv g x ≠ 0)
    (hginf : Tendsto g atTop atTop ∨ Tendsto g atTop atBot)
    (hlim : Tendsto (fun x ↦ deriv f x / deriv g x) atTop (𝓝 L)) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 L) := sorry

/-- Theorem 6.22 (Darboux's Theorem): if $f$ is differentiable on $[\alpha, \beta]$ and $k$ lies
strictly between $f'(\alpha)$ and $f'(\beta)$, then $f'(c) = k$ for some $c \in (\alpha, \beta)$. -/
theorem darboux {f : ℝ → ℝ} {α β k : ℝ} (hαβ : α < β)
    (hdiff : DifferentiableOn ℝ f (Icc α β))
    (hk : (derivWithin f (Icc α β) α < k ∧ k < derivWithin f (Icc α β) β) ∨
          (derivWithin f (Icc α β) β < k ∧ k < derivWithin f (Icc α β) α)) :
    ∃ c ∈ Ioo α β, deriv f c = k := sorry

/-! ## Chapter 7: Taylor's theorem and Newton's method -/

/-- Definition 7.1 (Linear approximation / linearization): $L_a(x) = f(a) + f'(a)(x - a)$. -/
def linearApprox (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  f a + deriv f a * (x - a)

/-- Theorem 7.2(1): $L_a(a) = f(a)$. -/
theorem linearApprox_self (f : ℝ → ℝ) (a : ℝ) :
    linearApprox f a a = f a := sorry

/-- Theorem 7.2(2): $L_a'(a) = f'(a)$. -/
theorem linearApprox_deriv (f : ℝ → ℝ) (a : ℝ) :
    HasDerivAt (linearApprox f a) (deriv f a) a := sorry

/-- Theorem 7.2(3): $L_a$ is the unique polynomial of degree $\le 1$ matching $f(a)$ and
$f'(a)$. -/
theorem linearApprox_unique (f : ℝ → ℝ) (a : ℝ) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ 1) (hval : p.eval a = f a)
    (hder : p.derivative.eval a = deriv f a) :
    ∀ x : ℝ, p.eval x = linearApprox f a x := sorry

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

/-- Definition 7.3 (Derivative matching property): $P_{n,a}^{(k)}(a) = f^{(k)}(a)$ for all
$k \le n$. -/
theorem taylorPoly_iteratedDeriv (f : ℝ → ℝ) (n : ℕ) (a : ℝ) {k : ℕ} (hk : k ≤ n) :
    iteratedDeriv k (taylorPoly f n a) a = iteratedDeriv k f a := sorry

/-- Definition 7.3 (Uniqueness of Taylor polynomial): $P_{n,a}$ is the unique polynomial of
degree $\le n$ whose derivatives up to order $n$ at $a$ match those of $f$. -/
theorem taylorPoly_unique (f : ℝ → ℝ) (n : ℕ) (a : ℝ) (p : Polynomial ℝ)
    (hdeg : p.natDegree ≤ n)
    (hder : ∀ k ≤ n, (Polynomial.derivative^[k] p).eval a = iteratedDeriv k f a) :
    ∀ x : ℝ, p.eval x = taylorPoly f n a x := sorry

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
          (x - a) ^ (n + 1) := sorry

/-- Theorem 7.5 (Taylor error bound): if $f^{(n+1)}$ is continuous on $[\alpha, \beta]$ and
$a \in [\alpha, \beta]$, with $M = \sup\{|f^{(n+1)}(t)| : t \in [\alpha, \beta]\}$, then for
every $x \in [\alpha, \beta]$, $|f(x) - P_{n,a}(x)| \le \frac{M}{(n+1)!} |x - a|^{n+1}$. -/
theorem taylor_error_bound {f : ℝ → ℝ} {α β a x : ℝ} {n : ℕ}
    (hαβ : α < β)
    (hcont : ContDiffOn ℝ (n + 1 : ℕ) f (Icc α β))
    (ha : a ∈ Icc α β) (hx : x ∈ Icc α β) :
    let M := sSup ((fun t ↦ |iteratedDerivWithin (n + 1) f (Icc α β) t|) '' Icc α β)
    |taylorRemainderWithin f (Icc α β) n a x| ≤
      M / (Nat.factorial (n + 1) : ℝ) * |x - a| ^ (n + 1) := sorry

/-- Theorem 7.6 ($e$ is irrational). -/
theorem irrational_exp_one : Irrational (Real.exp 1) := sorry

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
    f c = 0 := sorry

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
            (M / (2 * m)) * |newtonIter f x₀ n - c| ^ 2 := sorry

end MATH147

end
