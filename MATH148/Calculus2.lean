import Mathlib

/-!
# MATH 148 — Calculus 2

Lean 4 formalization of Chapters 1–7 from the MATH 148 (Calculus 2) lecture notes.

Conventions:
* Course definitions (partitions, Riemann and Darboux sums, improper integrals,
  numerical integration rules, geometric formulas, series, uniform convergence,
  power series, and Taylor polynomials) are given explicitly as `def`s when
  Mathlib's version differs from the course's.
* Each result is identified by its formal name (or a short form of it), both in
  its Lean name and in its docstring, never by a number from the notes.
* All theorem proofs are currently left as `sorry`.
-/

open Real Filter Topology Set
open scoped Pointwise ContDiff

noncomputable section

namespace MATH148

/-! ## Chapter 1: The Riemann Integral -/

/-- A partition of the closed interval $[a, b]$ into $n \ge 1$ subintervals
$a = x_0 < x_1 < \dots < x_n = b$. -/
structure Partition (a b : ℝ) where
  /-- Number of subintervals in the partition. -/
  n : ℕ
  /-- A partition has at least one subinterval. -/
  hn : 0 < n
  /-- Strictly increasing grid points $x_0 < x_1 < \dots < x_n$. -/
  pts : Fin (n + 1) → ℝ
  /-- Strict monotonicity of grid points. -/
  strictMono : StrictMono pts
  /-- Left endpoint equals $a$. -/
  left_eq : pts 0 = a
  /-- Right endpoint equals $b$. -/
  right_eq : pts (Fin.last n) = b

namespace Partition

/-- Length $\Delta x_k = x_k - x_{k-1}$ of the $k$-th subinterval of a partition. -/
def delta {a b : ℝ} (X : Partition a b) (k : Fin X.n) : ℝ :=
  X.pts k.succ - X.pts k.castSucc

/-- Mesh (norm) $\|X\| = \max_k \Delta x_k$ of a partition. -/
def mesh {a b : ℝ} (X : Partition a b) : ℝ :=
  Finset.univ.sup' ⟨⟨0, X.hn⟩, Finset.mem_univ _⟩ (fun k ↦ X.delta k)

/-- The set of grid points $\{x_0, x_1, \dots, x_n\}$ of a partition. -/
def points {a b : ℝ} (X : Partition a b) : Set ℝ :=
  Set.range X.pts

/-- The uniform partition of $[a, b]$ into $n \ge 1$ subintervals of equal width. -/
def uniform {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 0 < n) : Partition a b where
  n := n
  hn := hn
  pts k := a + (b - a) / (n : ℝ) * (k.1 : ℝ)
  strictMono := by
    intro i j hij
    have hpos : (0 : ℝ) < (b - a) / (n : ℝ) := by positivity
    have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij
    linarith [mul_lt_mul_of_pos_left hlt hpos]
  left_eq := by simp
  right_eq := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    simp only [Fin.val_last]
    field_simp
    ring

end Partition

/-- Sample points $t_k \in [x_{k-1}, x_k]$ for each subinterval of a partition $X$. -/
def IsSamplePoints {a b : ℝ} (X : Partition a b) (t : Fin X.n → ℝ) : Prop :=
  ∀ k : Fin X.n, t k ∈ Icc (X.pts k.castSucc) (X.pts k.succ)

/-- The Riemann sum $\sum_{k=1}^n f(t_k)\,\Delta x_k$ for $f$, partition $X$, and sample $t$. -/
def riemannSum (f : ℝ → ℝ) {a b : ℝ} (X : Partition a b) (t : Fin X.n → ℝ) : ℝ :=
  ∑ k : Fin X.n, f (t k) * X.delta k

/-- $S$ is a Riemann sum of $f$ on partition $X$ if $S = \sum f(t_k)\Delta x_k$ for some sample
points $t$. -/
def IsRiemannSum (f : ℝ → ℝ) {a b : ℝ} (X : Partition a b) (S : ℝ) : Prop :=
  ∃ t : Fin X.n → ℝ, IsSamplePoints X t ∧ S = riemannSum f X t

/-- $f$ has Riemann integral $I$ on $[a, b]$ ($a < b$): $f$ is bounded on $[a, b]$ and its
Riemann sums tend to $I$ as the mesh $\|X\| \to 0$. -/
def HasRiemannIntegral (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ (∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (X : Partition a b), X.mesh < δ →
      ∀ t : Fin X.n → ℝ, IsSamplePoints X t → |riemannSum f X t - I| < ε

/-- $f$ is Riemann integrable on $[a, b]$. -/
def RiemannIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasRiemannIntegral f a b I

/-- The signed Riemann integral $\int_a^b f(x)\,dx$: equals the Riemann integral when $a < b$,
$0$ when $a = b$, and $-\int_b^a f(x)\,dx$ when $b < a$. -/
def riemannIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  open Classical in
  if a < b then
    if hi : RiemannIntegrable f a b then hi.choose else 0
  else if b < a then
    if hi : RiemannIntegrable f b a then -hi.choose else 0
  else 0

/-- The upper Darboux sum $U(f, X) = \sum_{k=1}^n M_k \Delta x_k$. -/
def upperSum (f : ℝ → ℝ) {a b : ℝ} (X : Partition a b) : ℝ :=
  ∑ k : Fin X.n, sSup (f '' Icc (X.pts k.castSucc) (X.pts k.succ)) * X.delta k

/-- The lower Darboux sum $L(f, X) = \sum_{k=1}^n m_k \Delta x_k$. -/
def lowerSum (f : ℝ → ℝ) {a b : ℝ} (X : Partition a b) : ℝ :=
  ∑ k : Fin X.n, sInf (f '' Icc (X.pts k.castSucc) (X.pts k.succ)) * X.delta k

/-- The upper Darboux integral $\overline{\int_a^b} f(x)\,dx = \inf_X U(f, X)$. -/
def upperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {u : ℝ | ∃ X : Partition a b, u = upperSum f X}

/-- The lower Darboux integral $\underline{\int_a^b} f(x)\,dx = \sup_X L(f, X)$. -/
def lowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup {l : ℝ | ∃ X : Partition a b, l = lowerSum f X}

/-- The Dirichlet function, equal to $1$ on $\mathbb{Q}$ and $0$ on
$\mathbb{R} \setminus \mathbb{Q}$. -/
def dirichletFn (x : ℝ) : ℝ :=
  open Classical in
  if ∃ q : ℚ, (q : ℝ) = x then 1 else 0

/-- $f$ is piecewise continuous on $[a, b]$ if there is a partition $X$ on each open subinterval
of which $f$ agrees with a function continuous on the closed subinterval. -/
def IsPiecewiseContinuous (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ (X : Partition a b) (g : Fin X.n → ℝ → ℝ),
    ∀ k : Fin X.n,
      ContinuousOn (g k) (Icc (X.pts k.castSucc) (X.pts k.succ)) ∧
      ∀ x ∈ Ioo (X.pts k.castSucc) (X.pts k.succ), f x = g k x

/-- **Telescoping sum of partition widths**: for any partition $X$ of $[a, b]$,
$\sum_{k=1}^n \Delta x_k = b - a$. -/
theorem partition_sum_delta {a b : ℝ} (X : Partition a b) :
    ∑ k : Fin X.n, X.delta k = b - a := by
  sorry

/-- **Uniqueness of the Riemann integral**: if $f$ has Riemann integrals $I$ and $J$ on $[a, b]$,
then $I = J$. -/
theorem riemann_integral_unique {f : ℝ → ℝ} {a b I J : ℝ}
    (hI : HasRiemannIntegral f a b I) (hJ : HasRiemannIntegral f a b J) :
    I = J := by
  sorry

/-- **Non-integrability of the Dirichlet function**: the Dirichlet function is not Riemann
integrable on $[0, 1]$. -/
theorem dirichlet_not_integrable :
    ¬ RiemannIntegrable dirichletFn 0 1 := by
  sorry

/-- **Riemann integral of a constant function**: for $a < b$ and $c \in \mathbb{R}$, the constant
function $c$ is Riemann integrable on $[a, b]$ with integral $c(b - a)$. -/
theorem riemann_integral_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    HasRiemannIntegral (fun _ ↦ c) a b (c * (b - a)) := by
  sorry

/-- **Riemann integral of the identity function**: for $a < b$, $x \mapsto x$ is Riemann
integrable on $[a, b]$ with integral $\frac{1}{2}(b^2 - a^2)$. -/
theorem riemann_integral_id {a b : ℝ} (hab : a < b) :
    HasRiemannIntegral (fun x ↦ x) a b ((1 / 2) * (b ^ 2 - a ^ 2)) := by
  sorry

/-- **Darboux sums as extrema of Riemann sums**: for bounded $f$ on $[a, b]$ and any partition
$X$, $U(f, X)$ is the supremum and $L(f, X)$ is the infimum of all Riemann sums on $X$, and every
Riemann sum lies between $L(f, X)$ and $U(f, X)$. -/
theorem darboux_sums_eq_extrema_riemannSums {f : ℝ → ℝ} {a b : ℝ} (X : Partition a b)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) :
    upperSum f X = sSup {S : ℝ | IsRiemannSum f X S} ∧
    lowerSum f X = sInf {S : ℝ | IsRiemannSum f X S} ∧
    ∀ S : ℝ, IsRiemannSum f X S → lowerSum f X ≤ S ∧ S ≤ upperSum f X := by
  sorry

/-- **Single-point refinement bounds**: adding one point $c \in (a, b) \setminus X$ to $X$
increases the lower sum and decreases the upper sum by at most $(M - m)\|X\|$. -/
theorem refinement_single_point_bounds {f : ℝ → ℝ} {a b m M c : ℝ}
    {X Y : Partition a b}
    (hf : ∀ x ∈ Icc a b, m ≤ f x ∧ f x ≤ M)
    (hc : c ∈ Ioo a b) (hnot : c ∉ X.points) (hY : Y.points = insert c X.points) :
    0 ≤ lowerSum f Y - lowerSum f X ∧ lowerSum f Y - lowerSum f X ≤ (M - m) * X.mesh ∧
    0 ≤ upperSum f X - upperSum f Y ∧ upperSum f X - upperSum f Y ≤ (M - m) * X.mesh := by
  sorry

/-- **Refinement monotonicity**: if $f$ is bounded on $[a, b]$ and $Y$ refines $X$, then
$L(f, X) \le L(f, Y) \le U(f, Y) \le U(f, X)$. -/
theorem refinement_mono {f : ℝ → ℝ} {a b : ℝ} {X Y : Partition a b}
    (hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) (href : X.points ⊆ Y.points) :
    lowerSum f X ≤ lowerSum f Y ∧
    lowerSum f Y ≤ upperSum f Y ∧
    upperSum f Y ≤ upperSum f X := by
  sorry

/-- **Lower sum bounded by upper sum**: for any two partitions $X, Y$ of $[a, b]$ and bounded $f$,
$L(f, X) \le U(f, Y)$. -/
theorem lowerSum_le_upperSum {f : ℝ → ℝ} {a b : ℝ} (X Y : Partition a b)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) :
    lowerSum f X ≤ upperSum f Y := by
  sorry

/-- **Lower integral bounded by upper integral**: for bounded $f$ on $[a, b]$ ($a < b$),
$\underline{\int_a^b} f \le \overline{\int_a^b} f$. -/
theorem lowerIntegral_le_upperIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) :
    lowerIntegral f a b ≤ upperIntegral f a b := by
  sorry

/-- **Darboux Criterion (Equivalent Definitions of Integrability)**: for bounded $f$ on $[a, b]$
($a < b$), the following are equivalent: (1) $f$ is Riemann integrable on $[a, b]$;
(2) for every $\varepsilon > 0$ there is a partition $X$ with $U(f, X) - L(f, X) < \varepsilon$;
(3) $\underline{\int_a^b} f = \overline{\int_a^b} f$. -/
theorem darboux_criterion {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hbdd : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M) :
    [RiemannIntegrable f a b,
     ∀ ε > 0, ∃ X : Partition a b, upperSum f X - lowerSum f X < ε,
     lowerIntegral f a b = upperIntegral f a b].TFAE := by
  sorry

/-- **Equality of Riemann and Darboux integrals**: when $f$ is Riemann integrable on $[a, b]$,
its Riemann integral equals both its lower and upper Darboux integrals. -/
theorem riemannIntegral_eq_darboux {f : ℝ → ℝ} {a b : ℝ}
    (hf : RiemannIntegrable f a b) :
    riemannIntegral f a b = lowerIntegral f a b ∧
    riemannIntegral f a b = upperIntegral f a b := by
  sorry

/-- **Product of integrable functions**: if $f$ and $g$ are Riemann integrable on $[a, b]$, then
$f \cdot g$ is Riemann integrable on $[a, b]$. -/
theorem integrable_mul {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b) :
    RiemannIntegrable (fun x ↦ f x * g x) a b := by
  sorry

/-- **Modification on finitely many points**: if $f$ and $g$ agree on $[a, b]$ except at finitely
many points, then $f$ is integrable iff $g$ is integrable, and their integrals are equal. -/
theorem integrable_congr_finite {f g : ℝ → ℝ} {a b : ℝ}
    (hfin : {x ∈ Icc a b | f x ≠ g x}.Finite) :
    (RiemannIntegrable f a b ↔ RiemannIntegrable g a b) ∧
    (RiemannIntegrable f a b → riemannIntegral f a b = riemannIntegral g a b) := by
  sorry

/-- **Integrability of continuous functions**: every continuous function on $[a, b]$ ($a < b$) is
Riemann integrable on $[a, b]$. -/
theorem continuousOn_riemannIntegrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    RiemannIntegrable f a b := by
  sorry

/-- **Convergence of Riemann sums along shrinking meshes**: if $f$ is integrable on $[a, b]$,
$(X_n)$ is a sequence of partitions with $\|X_n\| \to 0$, and $S_n$ is a Riemann sum of $f$ on
$X_n$, then $S_n \to \int_a^b f(x)\,dx$. -/
theorem tendsto_riemannSum_of_mesh_tendsto_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : RiemannIntegrable f a b)
    (X : ℕ → Partition a b) (hmesh : Tendsto (fun n ↦ (X n).mesh) atTop (nhds 0))
    (S : ℕ → ℝ) (hS : ∀ n, IsRiemannSum f (X n) (S n)) :
    Tendsto S atTop (nhds (riemannIntegral f a b)) := by
  sorry

/-- **Limit of uniform right-endpoint Riemann sums**: if $f$ is integrable on $[a, b]$, then
$\lim_{n \to \infty} \sum_{k=1}^n f\!\left(a + \frac{b-a}{n}k\right)\frac{b-a}{n} = \int_a^b f$.
-/
theorem tendsto_right_riemannSum {f : ℝ → ℝ} {a b : ℝ}
    (hf : RiemannIntegrable f a b) :
    Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        f (a + (b - a) / (n : ℝ) * (k : ℝ)) * ((b - a) / (n : ℝ)))
      atTop (nhds (riemannIntegral f a b)) := by
  sorry

/-- **Standard power summation formulas**: closed forms for $\sum_{k=1}^n 1$, $\sum_{k=1}^n k$,
$\sum_{k=1}^n k^2$, and $\sum_{k=1}^n k^3$. -/
theorem summation_formulas (n : ℕ) :
    (∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)) = n ∧
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 ∧
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2) = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 ∧
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 3) = (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 / 4 := by
  sorry

/-- **Linearity of the Riemann integral**: for integrable $f, g$ on $[a, b]$ and $c \in \mathbb{R}$,
$f + g$ and $c f$ are integrable with $\int_a^b (f + g) = \int_a^b f + \int_a^b g$ and
$\int_a^b c f = c \int_a^b f$. -/
theorem riemannIntegral_linearity {f g : ℝ → ℝ} {a b : ℝ} (c : ℝ)
    (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b) :
    RiemannIntegrable (fun x ↦ f x + g x) a b ∧
    riemannIntegral (fun x ↦ f x + g x) a b = riemannIntegral f a b + riemannIntegral g a b ∧
    RiemannIntegrable (fun x ↦ c * f x) a b ∧
    riemannIntegral (fun x ↦ c * f x) a b = c * riemannIntegral f a b := by
  sorry

/-- **Comparison Property of the Riemann integral**: if $f, g$ are integrable on $[a, b]$ and
$f(x) \le g(x)$ on $[a, b]$, then $\int_a^b f \le \int_a^b g$. -/
theorem riemannIntegral_comparison {f g : ℝ → ℝ} {a b : ℝ}
    (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b)
    (hle : ∀ x ∈ Icc a b, f x ≤ g x) :
    riemannIntegral f a b ≤ riemannIntegral g a b := by
  sorry

/-- **Absolute value estimate for the Riemann integral**: if $f$ is integrable on $[a, b]$, then
$|f|$ is integrable on $[a, b]$ and $\left|\int_a^b f\right| \le \int_a^b |f|$. -/
theorem riemannIntegral_abs {f : ℝ → ℝ} {a b : ℝ}
    (hf : RiemannIntegrable f a b) :
    RiemannIntegrable (fun x ↦ |f x|) a b ∧
    |riemannIntegral f a b| ≤ riemannIntegral (fun x ↦ |f x|) a b := by
  sorry

/-- **Interval additivity of the Riemann integral**: for $a < b < c$ and bounded $f$ on $[a, c]$,
$f$ is integrable on $[a, c]$ iff it is integrable on both $[a, b]$ and $[b, c]$, and then
$\int_a^b f + \int_b^c f = \int_a^c f$. -/
theorem riemannIntegral_additivity {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (hbdd : ∃ M : ℝ, ∀ x ∈ Icc a c, |f x| ≤ M) :
    (RiemannIntegrable f a c ↔ RiemannIntegrable f a b ∧ RiemannIntegrable f b c) ∧
    (RiemannIntegrable f a c →
      riemannIntegral f a b + riemannIntegral f b c = riemannIntegral f a c) := by
  sorry

/-- **Integrability of piecewise continuous functions**: every piecewise continuous function on
$[a, b]$ is Riemann integrable, and its integral is the sum of the integrals of its continuous
pieces over the subintervals of the partition. -/
theorem piecewiseContinuous_integrable {f : ℝ → ℝ} {a b : ℝ}
    (X : Partition a b) (g : Fin X.n → ℝ → ℝ)
    (hg : ∀ k : Fin X.n,
      ContinuousOn (g k) (Icc (X.pts k.castSucc) (X.pts k.succ)) ∧
      ∀ x ∈ Ioo (X.pts k.castSucc) (X.pts k.succ), f x = g k x) :
    RiemannIntegrable f a b ∧
    riemannIntegral f a b = ∑ k : Fin X.n, riemannIntegral (g k) (X.pts k.castSucc) (X.pts k.succ)
    := by
  sorry

/-- **Signed interval additivity in any order**: for any $a, b, c \in \mathbb{R}$, if $f$ is
integrable on the closed interval spanning $a, b, c$, then
$\int_a^b f + \int_b^c f = \int_a^c f$. -/
theorem riemannIntegral_additivity_any_order {f : ℝ → ℝ} {a b c : ℝ}
    (hf : min a (min b c) < max a (max b c) →
      RiemannIntegrable f (min a (min b c)) (max a (max b c))) :
    riemannIntegral f a b + riemannIntegral f b c = riemannIntegral f a c := by
  sorry

/-- **Fundamental Theorem of Calculus (Part 1)**: if $f$ is integrable on $[a, b]$ and
$F(x) = \int_a^x f(t)\,dt$, then $F$ is continuous on $[a, b]$, and at any $x \in [a, b]$ where
$f$ is continuous relative to $[a, b]$, $F'(x) = f(x)$. -/
theorem ftc_part1 {f : ℝ → ℝ} {a b : ℝ} (hf : RiemannIntegrable f a b) :
    ContinuousOn (fun x ↦ riemannIntegral f a x) (Icc a b) ∧
    ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (fun t ↦ riemannIntegral f a t) (f x) (Icc a b) x := by
  sorry

/-- **Fundamental Theorem of Calculus (Part 2)**: if $f$ is integrable on $[a, b]$ and $F$ is an
antiderivative of $f$ on $[a, b]$, then $\int_a^b f(x)\,dx = F(b) - F(a)$. -/
theorem ftc_part2 {f F : ℝ → ℝ} {a b : ℝ} (hf : RiemannIntegrable f a b)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    riemannIntegral f a b = F b - F a := by
  sorry

/-- **Uniqueness of antiderivatives up to a constant**: if $F$ and $G$ have the same derivative
on an interval $I$, then $G - F$ is constant on $I$. -/
theorem antiderivative_unique_up_to_const {f F G : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hF : ∀ x ∈ I, HasDerivWithinAt F (f x) I x)
    (hG : ∀ x ∈ I, HasDerivWithinAt G (f x) I x) :
    ∃ c : ℝ, ∀ x ∈ I, G x = F x + c := by
  sorry

/-! ## Chapter 2: Methods of Integration -/

/-- Left-endpoint Riemann sum approximation $L_n$ of $\int_a^b f(x)\,dx$. -/
def leftApprox (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (n : ℝ)) * ∑ k ∈ Finset.range n, f (a + (k : ℝ) * ((b - a) / (n : ℝ)))

/-- Right-endpoint Riemann sum approximation $R_n$ of $\int_a^b f(x)\,dx$. -/
def rightApprox (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (n : ℝ)) * ∑ k ∈ Finset.range n, f (a + ((k + 1 : ℕ) : ℝ) * ((b - a) / (n : ℝ)))

/-- Midpoint rule approximation $M_n$ of $\int_a^b f(x)\,dx$. -/
def midpointApprox (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (n : ℝ)) *
    ∑ k ∈ Finset.range n, f (a + ((k : ℝ) + 1 / 2) * ((b - a) / (n : ℝ)))

/-- Trapezoidal rule approximation $T_n$ of $\int_a^b f(x)\,dx$. -/
def trapezoidalApprox (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (2 * (n : ℝ))) *
    ∑ k ∈ Finset.range (n + 1),
      (if k = 0 ∨ k = n then (1 : ℝ) else 2) * f (a + (k : ℝ) * ((b - a) / (n : ℝ)))

/-- Simpson's rule approximation $S_n$ of $\int_a^b f(x)\,dx$ (intended for even $n \ge 2$). -/
def simpsonApprox (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  ((b - a) / (3 * (n : ℝ))) *
    ∑ k ∈ Finset.range (n + 1),
      (if k = 0 ∨ k = n then (1 : ℝ) else if k % 2 = 1 then 4 else 2) *
        f (a + (k : ℝ) * ((b - a) / (n : ℝ)))

/-- Improper integral on $[a, b)$: $f$ is integrable on $[a, t]$ for all $t \in (a, b)$ and
$\lim_{t \to b^-} \int_a^t f = I$. -/
def HasImproperIntegralRight (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ (∀ t ∈ Ioo a b, RiemannIntegrable f a t) ∧
    Tendsto (fun t ↦ riemannIntegral f a t) (nhdsWithin b (Iio b)) (nhds I)

/-- Improper integral on $[a, \infty)$: $f$ is integrable on $[a, t]$ for all $t > a$ and
$\lim_{t \to \infty} \int_a^t f = I$. -/
def HasImproperIntegralIci (f : ℝ → ℝ) (a I : ℝ) : Prop :=
  (∀ t > a, RiemannIntegrable f a t) ∧
    Tendsto (fun t ↦ riemannIntegral f a t) atTop (nhds I)

/-- Improper integral on $(a, b]$: $f$ is integrable on $[t, b]$ for all $t \in (a, b)$ and
$\lim_{t \to a^+} \int_t^b f = I$. -/
def HasImproperIntegralLeft (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ (∀ t ∈ Ioo a b, RiemannIntegrable f t b) ∧
    Tendsto (fun t ↦ riemannIntegral f t b) (nhdsWithin a (Ioi a)) (nhds I)

/-- Improper integral on $(-\infty, b]$: $f$ is integrable on $[t, b]$ for all $t < b$ and
$\lim_{t \to -\infty} \int_t^b f = I$. -/
def HasImproperIntegralIic (f : ℝ → ℝ) (b I : ℝ) : Prop :=
  (∀ t < b, RiemannIntegrable f t b) ∧
    Tendsto (fun t ↦ riemannIntegral f t b) atBot (nhds I)

/-- Improper integral on $(a, b)$: there exists $c \in (a, b)$ such that the improper integrals
on $(a, c]$ and $[c, b)$ both exist and sum to $I$. -/
def HasImproperIntegralOpen (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ∃ c ∈ Ioo a b, ∃ I₁ I₂ : ℝ,
    HasImproperIntegralLeft f a c I₁ ∧ HasImproperIntegralRight f c b I₂ ∧ I = I₁ + I₂

/-- Improper integrability on $[a, b)$. -/
def ImproperlyIntegrableRight (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasImproperIntegralRight f a b I

/-- Improper integrability on $[a, \infty)$. -/
def ImproperlyIntegrableIci (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ I : ℝ, HasImproperIntegralIci f a I

/-- Improper integrability on $(a, b]$. -/
def ImproperlyIntegrableLeft (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasImproperIntegralLeft f a b I

/-- Improper integrability on $(-\infty, b]$. -/
def ImproperlyIntegrableIic (f : ℝ → ℝ) (b : ℝ) : Prop :=
  ∃ I : ℝ, HasImproperIntegralIic f b I

/-- Improper integrability on $(a, b)$. -/
def ImproperlyIntegrableOpen (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I : ℝ, HasImproperIntegralOpen f a b I

/-- **Basic table of antiderivatives**: elementary derivative identities underlying the basic
integration formulas. -/
theorem basic_antiderivatives :
    (∀ (p : ℝ), p ≠ -1 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ t ^ (p + 1) / (p + 1)) (x ^ p) x) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t : ℝ ↦ Real.log |t|) (x⁻¹) x) ∧
    (∀ x : ℝ, HasDerivAt Real.exp (Real.exp x) x) ∧
    (∀ a : ℝ, 0 < a → a ≠ 1 → ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ a ^ t / Real.log a) (a ^ x) x) ∧
    (∀ x > 0, HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log x) x) ∧
    (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin x) x) ∧
    (∀ x : ℝ, HasDerivAt Real.sin (Real.cos x) x) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 → HasDerivAt Real.tan ((Real.cos x) ^ 2)⁻¹ x) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ (Real.cos t)⁻¹) ((Real.cos x)⁻¹ * Real.tan x) x) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ -Real.log |Real.cos t|) (Real.tan x) x) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 → (Real.cos x)⁻¹ + Real.tan x ≠ 0 →
      HasDerivAt (fun t : ℝ ↦ Real.log |(Real.cos t)⁻¹ + Real.tan t|) (Real.cos x)⁻¹ x) ∧
    (∀ x : ℝ, HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x) ∧
    (∀ x : ℝ, |x| < 1 → HasDerivAt Real.arcsin (1 / √(1 - x ^ 2)) x) := by
  sorry

/-- **Substitution Rule (Change of Variables)**: if $g$ has integrable derivative $g'$ on $[a, b]$
and $f$ is continuous on $g([a, b])$, then
$\int_a^b f(g(x)) g'(x)\,dx = \int_{g(a)}^{g(b)} f(u)\,du$. -/
theorem substitution_rule {f g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hg' : RiemannIntegrable g' a b)
    (hf : ContinuousOn f (g '' Icc a b)) :
    RiemannIntegrable (fun x ↦ f (g x) * g' x) a b ∧
    riemannIntegral (fun x ↦ f (g x) * g' x) a b = riemannIntegral f (g a) (g b) := by
  sorry

/-- **Integration by Parts**: if $f, g$ have integrable derivatives $f', g'$ on $[a, b]$, then
$\int_a^b f(x) g'(x)\,dx = f(b)g(b) - f(a)g(a) - \int_a^b g(x) f'(x)\,dx$. -/
theorem integration_by_parts {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hf' : RiemannIntegrable f' a b) (hg' : RiemannIntegrable g' a b) :
    riemannIntegral (fun x ↦ f x * g' x) a b =
      f b * g b - f a * g a - riemannIntegral (fun x ↦ g x * f' x) a b := by
  sorry

/-- **Reduction formula for powers of sine**: for $n \ge 2$,
$\int_a^b \sin^n x\,dx = \left[-\frac{1}{n}\sin^{n-1}x\cos x\right]_a^b +
\frac{n-1}{n}\int_a^b \sin^{n-2} x\,dx$. -/
theorem sin_pow_reduction {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 2 ≤ n) :
    riemannIntegral (fun x ↦ Real.sin x ^ n) a b =
      (-(1 / (n : ℝ)) * Real.sin b ^ (n - 1) * Real.cos b +
        (1 / (n : ℝ)) * Real.sin a ^ (n - 1) * Real.cos a) +
      (((n : ℝ) - 1) / (n : ℝ)) * riemannIntegral (fun x ↦ Real.sin x ^ (n - 2)) a b := by
  sorry

/-- **Product-to-sum trigonometric identities**: expressing products of sines and cosines as
sums and differences. -/
theorem product_to_sum_identities (A B : ℝ) :
    Real.cos (A - B) - Real.cos (A + B) = 2 * Real.sin A * Real.sin B ∧
    Real.cos (A - B) + Real.cos (A + B) = 2 * Real.cos A * Real.cos B ∧
    Real.sin (A - B) + Real.sin (A + B) = 2 * Real.sin A * Real.cos B := by
  sorry

/-- **Weierstrass half-angle substitution identities**: for $u = \tan(x/2)$ (with
$\cos(x/2) \ne 0$), $\sin x = \frac{2u}{1+u^2}$ and $\cos x = \frac{1-u^2}{1+u^2}$. -/
theorem weierstrass_substitution_identities {x : ℝ} (hcos : Real.cos (x / 2) ≠ 0) :
    let u := Real.tan (x / 2)
    Real.sin x = 2 * u / (1 + u ^ 2) ∧ Real.cos x = (1 - u ^ 2) / (1 + u ^ 2) := by
  sorry

/-- **Trapezoidal rule as average of left and right sums**: for $n \ge 1$,
$T_n = \frac{L_n + R_n}{2}$. -/
theorem trapezoidal_eq_avg_left_right (f : ℝ → ℝ) (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    trapezoidalApprox f a b n = (leftApprox f a b n + rightApprox f a b n) / 2 := by
  sorry

/-- **Error bound for the left-endpoint rule**: if $|f'(x)| \le M_1$ on $[a, b]$, then
$\left|\int_a^b f - L_n\right| \le \frac{(b - a)^2}{2n} M_1$. -/
theorem leftApprox_error_bound {f : ℝ → ℝ} {a b M₁ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hcont : ContDiffOn ℝ 1 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M₁) :
    |riemannIntegral f a b - leftApprox f a b n| ≤ (b - a) ^ 2 / (2 * (n : ℝ)) * M₁ := by
  sorry

/-- **Error bound for the right-endpoint rule**: if $|f'(x)| \le M_1$ on $[a, b]$, then
$\left|\int_a^b f - R_n\right| \le \frac{(b - a)^2}{2n} M_1$. -/
theorem rightApprox_error_bound {f : ℝ → ℝ} {a b M₁ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hcont : ContDiffOn ℝ 1 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M₁) :
    |riemannIntegral f a b - rightApprox f a b n| ≤ (b - a) ^ 2 / (2 * (n : ℝ)) * M₁ := by
  sorry

/-- **Error bound for the trapezoidal rule**: if $|f''(x)| \le M_2$ on $[a, b]$, then
$\left|\int_a^b f - T_n\right| \le \frac{(b - a)^3}{12 n^2} M_2$. -/
theorem trapezoidalApprox_error_bound {f : ℝ → ℝ} {a b M₂ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hcont : ContDiffOn ℝ 2 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) x| ≤ M₂) :
    |riemannIntegral f a b - trapezoidalApprox f a b n| ≤
      (b - a) ^ 3 / (12 * (n : ℝ) ^ 2) * M₂ := by
  sorry

/-- **Error bound for the midpoint rule**: if $|f''(x)| \le M_2$ on $[a, b]$, then
$\left|\int_a^b f - M_n\right| \le \frac{(b - a)^3}{24 n^2} M_2$. -/
theorem midpointApprox_error_bound {f : ℝ → ℝ} {a b M₂ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (hcont : ContDiffOn ℝ 2 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, |iteratedDerivWithin 2 f (Icc a b) x| ≤ M₂) :
    |riemannIntegral f a b - midpointApprox f a b n| ≤
      (b - a) ^ 3 / (24 * (n : ℝ) ^ 2) * M₂ := by
  sorry

/-- **Error bound for Simpson's rule**: for even $n \ge 2$, if $|f^{(4)}(x)| \le M_4$ on $[a, b]$,
then $\left|\int_a^b f - S_n\right| \le \frac{(b - a)^5}{180 n^4} M_4$. -/
theorem simpsonApprox_error_bound {f : ℝ → ℝ} {a b M₄ : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (heven : Even n) (hcont : ContDiffOn ℝ 4 f (Icc a b))
    (hM : ∀ x ∈ Icc a b, |iteratedDerivWithin 4 f (Icc a b) x| ≤ M₄) :
    |riemannIntegral f a b - simpsonApprox f a b n| ≤
      (b - a) ^ 5 / (180 * (n : ℝ) ^ 4) * M₄ := by
  sorry

/-- **Independence of split point for improper integrals**: if an improper integral on $(a, b)$
converges to $I$ using some split point, then it converges to $I$ using any split point
$d \in (a, b)$. -/
theorem improperIntegralOpen_indep_split {f : ℝ → ℝ} {a b d I : ℝ}
    (h : HasImproperIntegralOpen f a b I) (hd : d ∈ Ioo a b) :
    ∃ I₁ I₂ : ℝ, HasImproperIntegralLeft f a d I₁ ∧ HasImproperIntegralRight f d b I₂ ∧
      I = I₁ + I₂ := by
  sorry

/-- **Fundamental Theorem of Calculus for improper integrals on $(a, b)$**: if $f$ is integrable
on every compact subinterval of $(a, b)$, $F' = f$ on $(a, b)$, and $F$ has finite one-sided limits
$L_a, L_b$ at $a^+$ and $b^-$, then $\int_a^b f = L_b - L_a$. -/
theorem ftc_improper_open {f F : ℝ → ℝ} {a b Lₐ L_b : ℝ} (hab : a < b)
    (hint : ∀ s t, a < s → s < t → t < b → RiemannIntegrable f s t)
    (hF : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x)
    (ha : Tendsto F (nhdsWithin a (Ioi a)) (nhds Lₐ))
    (hb : Tendsto F (nhdsWithin b (Iio b)) (nhds L_b)) :
    HasImproperIntegralOpen f a b (L_b - Lₐ) := by
  sorry

/-- **Fundamental Theorem of Calculus for improper integrals on $[a, \infty)$**: if $f$ is
integrable on $[a, t]$ for all $t > a$, $F' = f$ on $[a, \infty)$, and
$\lim_{t \to \infty} F(t) = L$, then $\int_a^\infty f = L - F(a)$. -/
theorem ftc_improper_Ici {f F : ℝ → ℝ} {a L : ℝ}
    (hint : ∀ t > a, RiemannIntegrable f a t)
    (hF : ∀ x ∈ Ici a, HasDerivWithinAt F (f x) (Ici a) x)
    (hlim : Tendsto F atTop (nhds L)) :
    HasImproperIntegralIci f a (L - F a) := by
  sorry

/-- **$p$-integral test on $(0, 1]$**: $\int_0^1 x^{-p}\,dx$ converges iff $p < 1$, in which case
its value is $\frac{1}{1 - p}$. -/
theorem p_integral_zero_one_iff (p : ℝ) :
    (ImproperlyIntegrableLeft (fun x ↦ x ^ (-p)) 0 1 ↔ p < 1) ∧
    (p < 1 → HasImproperIntegralLeft (fun x ↦ x ^ (-p)) 0 1 (1 / (1 - p))) := by
  sorry

/-- **$p$-integral test on $[1, \infty)$**: $\int_1^\infty x^{-p}\,dx$ converges iff $p > 1$, in
which case its value is $\frac{1}{p - 1}$. -/
theorem p_integral_one_inf_iff (p : ℝ) :
    (ImproperlyIntegrableIci (fun x ↦ x ^ (-p)) 1 ↔ 1 < p) ∧
    (1 < p → HasImproperIntegralIci (fun x ↦ x ^ (-p)) 1 (1 / (p - 1))) := by
  sorry

/-- **Comparison test for improper integrals on $(a, b)$**: if $0 \le f \le g$ on $(a, b)$,
$f$ is locally integrable, and $\int_a^b g = I_g$ converges, then $\int_a^b f$ converges to some
$I_f \le I_g$. -/
theorem improperIntegral_comparison_open {f g : ℝ → ℝ} {a b I_g : ℝ}
    (hf_int : ∀ s t, a < s → s < t → t < b → RiemannIntegrable f s t)
    (hfg : ∀ x ∈ Ioo a b, 0 ≤ f x ∧ f x ≤ g x)
    (hg : HasImproperIntegralOpen g a b I_g) :
    ∃ I_f : ℝ, HasImproperIntegralOpen f a b I_f ∧ I_f ≤ I_g := by
  sorry

/-- **Comparison test for improper integrals on $[a, \infty)$**: if $0 \le f \le g$ on
$[a, \infty)$, $f$ is integrable on every $[a, t]$, and $\int_a^\infty g = I_g$ converges, then
$\int_a^\infty f$ converges to some $I_f \le I_g$. -/
theorem improperIntegral_comparison_Ici {f g : ℝ → ℝ} {a I_g : ℝ}
    (hf_int : ∀ t > a, RiemannIntegrable f a t)
    (hfg : ∀ x ∈ Ici a, 0 ≤ f x ∧ f x ≤ g x)
    (hg : HasImproperIntegralIci g a I_g) :
    ∃ I_f : ℝ, HasImproperIntegralIci f a I_f ∧ I_f ≤ I_g := by
  sorry

/-- **Absolute convergence (estimation) for improper integrals on $(a, b)$**: if $f$ is locally
integrable and $\int_a^b |f| = I_{\text{abs}}$ converges, then $\int_a^b f$ converges to some
$I_f$ with $|I_f| \le I_{\text{abs}}$. -/
theorem improperIntegral_estimation_open {f : ℝ → ℝ} {a b I_abs : ℝ}
    (hf_int : ∀ s t, a < s → s < t → t < b → RiemannIntegrable f s t)
    (habs : HasImproperIntegralOpen (fun x ↦ |f x|) a b I_abs) :
    ∃ I_f : ℝ, HasImproperIntegralOpen f a b I_f ∧ |I_f| ≤ I_abs := by
  sorry

/-- **Absolute convergence (estimation) for improper integrals on $[a, \infty)$**: if $f$ is
integrable on every $[a, t]$ and $\int_a^\infty |f| = I_{\text{abs}}$ converges, then
$\int_a^\infty f$ converges to some $I_f$ with $|I_f| \le I_{\text{abs}}$. -/
theorem improperIntegral_estimation_Ici {f : ℝ → ℝ} {a I_abs : ℝ}
    (hf_int : ∀ t > a, RiemannIntegrable f a t)
    (habs : HasImproperIntegralIci (fun x ↦ |f x|) a I_abs) :
    ∃ I_f : ℝ, HasImproperIntegralIci f a I_f ∧ |I_f| ≤ I_abs := by
  sorry

/-! ## Chapter 3: Applications of the Definite Integral -/

/-- Area between two curves $y = f(x)$ and $y = g(x)$ on $[a, b]$. -/
def areaBetweenCurves (f g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral (fun x ↦ |g x - f x|) a b

/-- Volume of a solid with cross-sectional area $A(x)$ for $x \in [a, b]$. -/
def volumeByCrossSection (A : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral A a b

/-- Volume of revolution around the $x$-axis (washer method) for $0 \le f(x) \le g(x)$ on
$[a, b]$. -/
def volumeOfRevolutionX (f g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral (fun x ↦ Real.pi * ((g x) ^ 2 - (f x) ^ 2)) a b

/-- Volume of revolution around the $y$-axis (cylindrical shell method) for $0 \le a < b$ and
$f(x) \le g(x)$ on $[a, b]$. -/
def volumeByShellsY (f g : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral (fun x ↦ 2 * Real.pi * x * (g x - f x)) a b

/-- Arc length of the graph $y = f(x)$ over $[a, b]$. -/
def arcLength (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral (fun x ↦ √(1 + (deriv f x) ^ 2)) a b

/-- Surface area of revolution of $y = f(x) \ge 0$ around the $x$-axis over $[a, b]$. -/
def surfaceAreaRevX (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral (fun x ↦ 2 * Real.pi * f x * √(1 + (deriv f x) ^ 2)) a b

/-- Surface area of revolution of $y = f(x)$ around the $y$-axis over $[a, b]$ ($0 \le a$). -/
def surfaceAreaRevY (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riemannIntegral (fun x ↦ 2 * Real.pi * x * √(1 + (deriv f x) ^ 2)) a b

/-- **Area of a circle**: for $r > 0$, $4 \int_0^r \sqrt{r^2 - x^2}\,dx = \pi r^2$. -/
theorem area_circle {r : ℝ} (hr : 0 < r) :
    4 * riemannIntegral (fun x ↦ √(r ^ 2 - x ^ 2)) 0 r = Real.pi * r ^ 2 := by
  sorry

/-- **Volume of a right circular cone**: revolving $y = \frac{r}{h}x$ on $[0, h]$ about the
$x$-axis gives volume $\frac{1}{3}\pi r^2 h$. -/
theorem volume_cone {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    volumeOfRevolutionX (fun _ ↦ 0) (fun x ↦ r / h * x) 0 h =
      (1 / 3) * Real.pi * r ^ 2 * h := by
  sorry

/-- **Volume of a sphere**: revolving $y = \sqrt{r^2 - x^2}$ on $[-r, r]$ about the $x$-axis
gives volume $\frac{4}{3}\pi r^3$. -/
theorem volume_sphere {r : ℝ} (hr : 0 < r) :
    2 * volumeOfRevolutionX (fun _ ↦ 0) (fun x ↦ √(r ^ 2 - x ^ 2)) 0 r =
      (4 / 3) * Real.pi * r ^ 3 := by
  sorry

/-- **Volume of a torus**: revolving the disk $(x - R)^2 + y^2 \le r^2$ ($0 < r < R$) about the
$y$-axis gives volume $2 \pi^2 r^2 R$. -/
theorem volume_torus {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    volumeByShellsY (fun x ↦ -√(r ^ 2 - (x - R) ^ 2)) (fun x ↦ √(r ^ 2 - (x - R) ^ 2))
      (R - r) (R + r) = 2 * Real.pi ^ 2 * r ^ 2 * R := by
  sorry

/-- **Surface area of a sphere**: the surface area of revolution of $y = \sqrt{r^2 - x^2}$ about
the $x$-axis over $(-r, r)$ equals $4\pi r^2$. -/
theorem surfaceArea_sphere {r : ℝ} (hr : 0 < r) :
    HasImproperIntegralOpen
      (fun x ↦ 2 * Real.pi * √(r ^ 2 - x ^ 2) * √(1 + (deriv (fun t ↦ √(r ^ 2 - t ^ 2)) x) ^ 2))
      (-r) r (4 * Real.pi * r ^ 2) := by
  sorry

/-- **Surface area of a torus**: revolving the circle $(x - R)^2 + y^2 = r^2$ ($0 < r < R$) about
the $y$-axis gives surface area $4\pi^2 r R$. -/
theorem surfaceArea_torus {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    HasImproperIntegralOpen
      (fun x ↦ 4 * Real.pi * x * √(1 + (deriv (fun t ↦ √(r ^ 2 - (t - R) ^ 2)) x) ^ 2))
      (R - r) (R + r) (4 * Real.pi ^ 2 * r * R) := by
  sorry

/-! ## Chapter 4: Parametric and Polar Curves -/

/-- Conversion from polar coordinates $(r, \theta)$ to Cartesian coordinates
$(r\cos\theta, r\sin\theta)$. -/
def polarToCartesian (r θ : ℝ) : ℝ × ℝ :=
  (r * Real.cos θ, r * Real.sin θ)

/-- Arc length of a parametric curve $(x(t), y(t))$ for $t \in [r, s]$. -/
def parametricArcLength (x y : ℝ → ℝ) (r s : ℝ) : ℝ :=
  riemannIntegral (fun t ↦ √((deriv x t) ^ 2 + (deriv y t) ^ 2)) r s

/-- Area of the polar region between $r = f(\theta)$ and $r = g(\theta)$ for
$\theta \in [\alpha, \beta]$. -/
def polarArea (f g : ℝ → ℝ) (α β : ℝ) : ℝ :=
  riemannIntegral (fun θ ↦ (1 / 2) * ((g θ) ^ 2 - (f θ) ^ 2)) α β

/-- Arc length of a polar curve $r = r(\theta)$ for $\theta \in [\alpha, \beta]$. -/
def polarArcLength (r : ℝ → ℝ) (α β : ℝ) : ℝ :=
  riemannIntegral (fun θ ↦ √((deriv r θ) ^ 2 + (r θ) ^ 2)) α β

/-- **First derivative of a parametric curve**: if $y(t) = g(x(t))$ near $t$ with $x'(t) \ne 0$,
then $g'(x(t)) = \frac{y'(t)}{x'(t)}$. -/
theorem parametric_first_deriv {x y g : ℝ → ℝ} {t x' y' g' : ℝ}
    (hxy : ∀ᶠ s in nhds t, y s = g (x s))
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (hg : HasDerivAt g g' (x t))
    (hx' : x' ≠ 0) :
    g' = y' / x' := by
  sorry

/-- **Second derivative of a parametric curve**: if $g'(x(t)) = q(t)$ near $t$ with $x'(t) \ne 0$,
then $g''(x(t)) = \frac{q'(t)}{x'(t)}$. -/
theorem parametric_second_deriv {x g' q : ℝ → ℝ} {t x' q' g'' : ℝ}
    (hq : ∀ᶠ s in nhds t, q s = g' (x s))
    (hx : HasDerivAt x x' t) (hqt : HasDerivAt q q' t) (hg' : HasDerivAt g' g'' (x t))
    (hx' : x' ≠ 0) :
    g'' = q' / x' := by
  sorry

/-- **Area under a parametric curve**: if $y(t) = g(x(t))$ with $g$ continuous on $x([r, s])$ and
$x'$ integrable on $[r, s]$, then $\int_{x(r)}^{x(s)} g(u)\,du = \int_r^s y(t) x'(t)\,dt$. -/
theorem parametric_area_formula {x x' y g : ℝ → ℝ} {r s : ℝ} (hrs : r < s)
    (hxy : ∀ t ∈ Icc r s, y t = g (x t))
    (hx : ∀ t ∈ Icc r s, HasDerivWithinAt x (x' t) (Icc r s) t)
    (hx' : RiemannIntegrable x' r s)
    (hg : ContinuousOn g (x '' Icc r s)) :
    riemannIntegral g (x r) (x s) = riemannIntegral (fun t ↦ y t * x' t) r s := by
  sorry

/-- **Parametric arc length agrees with explicit arc length**: if $y(t) = g(x(t))$ on $[r, s]$
with $x' > 0$ continuous and $g'$ continuous, then the parametric arc length equals the explicit
arc length of $g$ over $[x(r), x(s)]$. -/
theorem parametric_arcLength_eq_explicit {x y g : ℝ → ℝ} {r s : ℝ} (hrs : r < s)
    (hxy : ∀ t ∈ Icc r s, y t = g (x t))
    (hx : ContDiffOn ℝ 1 x (Icc r s))
    (hxpos : ∀ t ∈ Icc r s, 0 < deriv x t)
    (hg : ContDiffOn ℝ 1 g (Icc (x r) (x s))) :
    arcLength g (x r) (x s) = parametricArcLength x y r s := by
  sorry

/-- **Polar–Cartesian coordinate relations**: for $(x, y) = (r\cos\theta, r\sin\theta)$,
$x^2 + y^2 = r^2$, and if $x \ne 0$ then $\tan\theta = y / x$. -/
theorem polar_cartesian_relations (r θ : ℝ) :
    let p := polarToCartesian r θ
    p.1 ^ 2 + p.2 ^ 2 = r ^ 2 ∧ (p.1 ≠ 0 → Real.tan θ = p.2 / p.1) := by
  sorry

/-- **Slope of a polar curve**: for $x(\theta) = r(\theta)\cos\theta$ and
$y(\theta) = r(\theta)\sin\theta$, when $x'(\theta) \ne 0$,
$\frac{dy}{dx} = \frac{r'(\theta)\sin\theta + r(\theta)\cos\theta}
{r'(\theta)\cos\theta - r(\theta)\sin\theta}$. -/
theorem polar_slope_formula {r : ℝ → ℝ} {θ r' : ℝ}
    (hr : HasDerivAt r r' θ) (hden : r' * Real.cos θ - r θ * Real.sin θ ≠ 0) :
    deriv (fun t ↦ r t * Real.sin t) θ / deriv (fun t ↦ r t * Real.cos t) θ =
      (r' * Real.sin θ + r θ * Real.cos θ) / (r' * Real.cos θ - r θ * Real.sin θ) := by
  sorry

/-- **Polar arc length speed identity**:
$(r'\cos\theta - r\sin\theta)^2 + (r'\sin\theta + r\cos\theta)^2 = (r')^2 + r^2$, so the
parametric arc length of $(r(\theta)\cos\theta, r(\theta)\sin\theta)$ equals its polar arc length.
-/
theorem polar_arcLength_eq_parametric {r : ℝ → ℝ} {α β : ℝ} (hαβ : α < β)
    (hr : ContDiffOn ℝ 1 r (Icc α β)) :
    (∀ θ : ℝ, ∀ r' : ℝ,
      (r' * Real.cos θ - r θ * Real.sin θ) ^ 2 + (r' * Real.sin θ + r θ * Real.cos θ) ^ 2 =
        r' ^ 2 + (r θ) ^ 2) ∧
    parametricArcLength (fun θ ↦ r θ * Real.cos θ) (fun θ ↦ r θ * Real.sin θ) α β =
      polarArcLength r α β := by
  sorry

/-! ## Chapter 5: Differential Equations -/

/-- Euler's method iterates $(x_n, y_n)$ for $y' = F(x, y)$ with initial value $(a, b)$ and step
size $h$. -/
def eulerStep (F : ℝ → ℝ → ℝ) (h a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    let p := eulerStep F h a b n
    (p.1 + h, p.2 + F p.1 p.2 * h)

/-- **General solution of a separable differential equation**: if $F' = f$ on $\mathbb{R}$,
$G' = g$ on an interval $I$, and $y$ is differentiable on $I$, then $f(y(x)) y'(x) = g(x)$ on $I$
iff there exists a constant $c$ with $F(y(x)) = G(x) + c$ on $I$. -/
theorem separable_de_general_solution {f F g G y y' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hF : ∀ u : ℝ, HasDerivAt F (f u) u)
    (hG : ∀ x ∈ I, HasDerivWithinAt G (g x) I x)
    (hy : ∀ x ∈ I, HasDerivWithinAt y (y' x) I x) :
    (∀ x ∈ I, f (y x) * y' x = g x) ↔ ∃ c : ℝ, ∀ x ∈ I, F (y x) = G x + c := by
  sorry

/-- **Integrating Factor Theorem for first-order linear differential equations**: with
$P' = p$, integrating factor $\lambda(x) = e^{P(x)}$, and $H' = \lambda q$ on an interval $I$,
$y' + p y = q$ on $I$ iff $y(x) = (H(x) + c) / \lambda(x)$ for some constant $c$. -/
theorem linear_first_order_de_general_solution {p P q H y y' : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hP : ∀ x ∈ I, HasDerivWithinAt P (p x) I x)
    (hH : ∀ x ∈ I, HasDerivWithinAt H (Real.exp (P x) * q x) I x)
    (hy : ∀ x ∈ I, HasDerivWithinAt y (y' x) I x) :
    (∀ x ∈ I, y' x + p x * y x = q x) ↔
      ∃ c : ℝ, ∀ x ∈ I, y x = (H x + c) / Real.exp (P x) := by
  sorry

/-- **Exponential growth and decay**: $y'(t) = k y(t)$ for all $t \in \mathbb{R}$ iff
$y(t) = y(0) e^{k t}$ for all $t \in \mathbb{R}$. -/
theorem exponential_growth_decay_solution {y : ℝ → ℝ} (k : ℝ) :
    (∀ t : ℝ, HasDerivAt y (k * y t) t) ↔ ∀ t : ℝ, y t = y 0 * Real.exp (k * t) := by
  sorry

/-- **Newton's Law of Cooling**: $T'(t) = k(K - T(t))$ for all $t \in \mathbb{R}$ iff
$T(t) = K + (T(0) - K) e^{-k t}$ for all $t \in \mathbb{R}$. -/
theorem newtons_law_of_cooling_solution {T : ℝ → ℝ} (k K : ℝ) :
    (∀ t : ℝ, HasDerivAt T (k * (K - T t)) t) ↔
      ∀ t : ℝ, T t = K + (T 0 - K) * Real.exp (-k * t) := by
  sorry

/-! ## Chapter 6: Sequences and Series of Real Numbers -/

/-- A real sequence $(a_n)$ is Cauchy if for every $\varepsilon > 0$ there is $N$ such that
$|a_m - a_n| < \varepsilon$ for all $m, n \ge N$. -/
def IsCauchySeq (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → |a m - a n| < ε

/-- The partial sum $S_\ell = \sum_{n=k}^\ell a_n$ of a series starting at index $k$. -/
def partialSumFrom (a : ℕ → ℝ) (k ℓ : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc k ℓ, a n

/-- The series $\sum_{n=k}^\infty a_n$ converges to $S$. -/
def SeriesConvergesTo (a : ℕ → ℝ) (k : ℕ) (S : ℝ) : Prop :=
  Tendsto (partialSumFrom a k) atTop (nhds S)

/-- The series $\sum_{n=k}^\infty a_n$ converges. -/
def SeriesConverges (a : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ S : ℝ, SeriesConvergesTo a k S

/-- The series $\sum_{n=k}^\infty a_n$ converges absolutely. -/
def SeriesConvergesAbs (a : ℕ → ℝ) (k : ℕ) : Prop :=
  SeriesConverges (fun n ↦ |a n|) k

/-- The series $\sum_{n=k}^\infty a_n$ is alternating from index $k$. -/
def IsAlternatingFrom (a : ℕ → ℝ) (k : ℕ) : Prop :=
  (∀ n ≥ k, a n = (-1 : ℝ) ^ n * |a n|) ∨
  (∀ n ≥ k, a n = (-1 : ℝ) ^ (n + 1) * |a n|)

/-- **Tail shift invariance for sequences**: $(a_n)$ converges to $L$ iff the shifted sequence
$(a_{n + \ell})$ converges to $L$. -/
theorem seq_shift_convergence (a : ℕ → ℝ) (ℓ : ℕ) (L : ℝ) :
    Tendsto a atTop (nhds L) ↔ Tendsto (fun n ↦ a (n + ℓ)) atTop (nhds L) := by
  sorry

/-- **Algebraic limit laws for sequences**: scalar multiples, sums, products, and quotients of
convergent sequences converge to the corresponding combinations of their limits. -/
theorem seq_algebra_limits {a b : ℕ → ℝ} {L₁ L₂ : ℝ} (c : ℝ)
    (ha : Tendsto a atTop (nhds L₁)) (hb : Tendsto b atTop (nhds L₂)) :
    Tendsto (fun n ↦ c * a n) atTop (nhds (c * L₁)) ∧
    Tendsto (fun n ↦ a n + b n) atTop (nhds (L₁ + L₂)) ∧
    Tendsto (fun n ↦ a n * b n) atTop (nhds (L₁ * L₂)) ∧
    (L₂ ≠ 0 → Tendsto (fun n ↦ a n / b n) atTop (nhds (L₁ / L₂))) := by
  sorry

/-- **Comparison and Squeeze Theorems for sequences**: eventual inequalities preserve limits, and
a sequence squeezed between two sequences with the same limit converges to that limit. -/
theorem seq_comparison_and_squeeze {a b c : ℕ → ℝ} {L₁ L₂ : ℝ} :
    ((∃ N, ∀ n ≥ N, a n ≤ b n) → Tendsto a atTop (nhds L₁) → Tendsto b atTop (nhds L₂) →
      L₁ ≤ L₂) ∧
    ((∃ N, ∀ n ≥ N, a n ≤ b n ∧ b n ≤ c n) →
      Tendsto a atTop (nhds L₁) → Tendsto c atTop (nhds L₁) →
      Tendsto b atTop (nhds L₁)) := by
  sorry

/-- **Absolute value limit properties for sequences**: $a_n \to L \implies |a_n| \to |L|$,
$|a_n| \to 0 \implies a_n \to 0$, and $|a_n| \le b_n \to 0 \implies a_n \to 0$. -/
theorem seq_abs_limits {a b : ℕ → ℝ} {L : ℝ} :
    (Tendsto a atTop (nhds L) → Tendsto (fun n ↦ |a n|) atTop (nhds |L|)) ∧
    (Tendsto (fun n ↦ |a n|) atTop (nhds 0) → Tendsto a atTop (nhds 0)) ∧
    ((∃ N, ∀ n ≥ N, |a n| ≤ b n) → Tendsto b atTop (nhds 0) → Tendsto a atTop (nhds 0)) := by
  sorry

/-- **Monotone Convergence Theorem for sequences**: an increasing sequence converges to its
supremum if bounded above and diverges to $+\infty$ otherwise; a decreasing sequence converges to
its infimum if bounded below and diverges to $-\infty$ otherwise. -/
theorem monotone_convergence_seq {a : ℕ → ℝ} :
    (Monotone a → BddAbove (Set.range a) → Tendsto a atTop (nhds (sSup (Set.range a)))) ∧
    (Monotone a → ¬ BddAbove (Set.range a) → Tendsto a atTop atTop) ∧
    (Antitone a → BddBelow (Set.range a) → Tendsto a atTop (nhds (sInf (Set.range a)))) ∧
    (Antitone a → ¬ BddBelow (Set.range a) → Tendsto a atTop atBot) := by
  sorry

/-- **Cauchy Criterion for sequences**: a real sequence converges iff it is Cauchy. -/
theorem cauchy_criterion_seq (a : ℕ → ℝ) :
    (∃ L : ℝ, Tendsto a atTop (nhds L)) ↔ IsCauchySeq a := by
  sorry

/-- **Sequential characterization of function limits**: $\lim_{x \to a} f(x) = b$ along
$A \setminus \{a\}$ iff $f(x_n) \to b$ for every sequence $(x_n)$ in $A \setminus \{a\}$ tending
to $a$. -/
theorem sequential_char_function_limit {f : ℝ → ℝ} {A : Set ℝ} {a b : ℝ} :
    Tendsto f (nhdsWithin a (A \ {a})) (nhds b) ↔
      ∀ x : ℕ → ℝ, (∀ n, x n ∈ A \ {a}) → Tendsto x atTop (nhds a) →
        Tendsto (fun n ↦ f (x n)) atTop (nhds b) := by
  sorry

/-- **Characterization of $\limsup$ and $\liminf$**: boundedness above/below corresponds to
finiteness of $\limsup$/$\liminf$ in $\overline{\mathbb{R}}$, and $a_n \to b$ iff
$\limsup a_n = \liminf a_n = b$. -/
theorem limsup_liminf_char (a : ℕ → ℝ) (b : ℝ) :
    (BddAbove (Set.range a) ↔ Filter.limsup (fun n ↦ (a n : EReal)) atTop < ⊤) ∧
    (BddBelow (Set.range a) ↔ (⊥ : EReal) < Filter.liminf (fun n ↦ (a n : EReal)) atTop) ∧
    (Tendsto a atTop (nhds b) ↔
      Filter.limsup (fun n ↦ (a n : EReal)) atTop = (b : EReal) ∧
      Filter.liminf (fun n ↦ (a n : EReal)) atTop = (b : EReal)) := by
  sorry

/-- **Geometric series**: for $a \ne 0$, $\sum_{n=k}^\infty a r^n$ converges iff $|r| < 1$, in
which case its sum is $\frac{a r^k}{1 - r}$. -/
theorem geometric_series {a r : ℝ} (ha : a ≠ 0) (k : ℕ) :
    (SeriesConverges (fun n ↦ a * r ^ n) k ↔ |r| < 1) ∧
    (|r| < 1 → SeriesConvergesTo (fun n ↦ a * r ^ n) k (a * r ^ k / (1 - r))) := by
  sorry

/-- **Tail shift invariance for series**: for $k \le m$, $\sum_{n=k}^\infty a_n$ converges iff
$\sum_{n=m}^\infty a_n$ converges, and their sums differ by $\sum_{n=k}^{m-1} a_n$. -/
theorem series_shift_convergence (a : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    (SeriesConverges a k ↔ SeriesConverges a m) ∧
    ∀ T : ℝ, SeriesConvergesTo a m T →
      SeriesConvergesTo a k ((∑ n ∈ Finset.Ico k m, a n) + T) := by
  sorry

/-- **Linearity of convergent series**: scalar multiples and sums of convergent series converge
to the corresponding linear combinations of their sums. -/
theorem series_linearity {a b : ℕ → ℝ} {k : ℕ} {A B : ℝ} (c : ℝ)
    (ha : SeriesConvergesTo a k A) (hb : SeriesConvergesTo b k B) :
    SeriesConvergesTo (fun n ↦ c * a n) k (c * A) ∧
    SeriesConvergesTo (fun n ↦ a n + b n) k (A + B) := by
  sorry

/-- **Dichotomy for nonnegative and nonpositive series**: a series with nonnegative terms either
converges or diverges to $+\infty$; a series with nonpositive terms either converges or diverges
to $-\infty$. -/
theorem series_sign_dichotomy {a : ℕ → ℝ} {k : ℕ} :
    ((∀ n ≥ k, 0 ≤ a n) →
      SeriesConverges a k ∨ Tendsto (partialSumFrom a k) atTop atTop) ∧
    ((∀ n ≥ k, a n ≤ 0) →
      SeriesConverges a k ∨ Tendsto (partialSumFrom a k) atTop atBot) := by
  sorry

/-- **Cauchy Criterion for series**: $\sum_{n=k}^\infty a_n$ converges iff for every
$\varepsilon > 0$ there is $N \ge k$ such that $|\sum_{n=\ell+1}^m a_n| < \varepsilon$ for all
$N \le \ell < m$. -/
theorem cauchy_criterion_series (a : ℕ → ℝ) (k : ℕ) :
    SeriesConverges a k ↔
      ∀ ε > 0, ∃ N ≥ k, ∀ ℓ m : ℕ, N ≤ ℓ → ℓ < m →
        |∑ n ∈ Finset.Icc (ℓ + 1) m, a n| < ε := by
  sorry

/-- **Divergence Test ($n$-th Term Test)**: if $\sum_{n=k}^\infty a_n$ converges, then
$\lim_{n \to \infty} a_n = 0$. -/
theorem divergence_test {a : ℕ → ℝ} {k : ℕ} (h : SeriesConverges a k) :
    Tendsto a atTop (nhds 0) := by
  sorry

/-- **Integral Test**: if $f$ is positive and decreasing on $[k, \infty)$ with $a_n = f(n)$ for
$n \ge k$, then $\sum_{n=k}^\infty a_n$ converges iff $\int_k^\infty f(x)\,dx$ converges, and
when convergent, the tail $\sum_{n=\ell+1}^\infty a_n$ lies between $\int_{\ell+1}^\infty f$ and
$\int_\ell^\infty f$. -/
theorem integral_test {f : ℝ → ℝ} {a : ℕ → ℝ} (k : ℕ)
    (hpos : ∀ x ∈ Ici (k : ℝ), 0 < f x)
    (hanti : AntitoneOn f (Ici (k : ℝ)))
    (ha : ∀ n ≥ k, a n = f (n : ℝ)) :
    (SeriesConverges a k ↔ ImproperlyIntegrableIci f (k : ℝ)) ∧
    ∀ ℓ ≥ k, ∀ S I₁ I₂ : ℝ,
      SeriesConvergesTo a (ℓ + 1) S →
      HasImproperIntegralIci f ((ℓ + 1 : ℕ) : ℝ) I₁ →
      HasImproperIntegralIci f (ℓ : ℝ) I₂ →
      I₁ ≤ S ∧ S ≤ I₂ := by
  sorry

/-- **$p$-Series Test**: $\sum_{n=1}^\infty \frac{1}{n^p}$ converges iff $p > 1$. -/
theorem p_series_test (p : ℝ) :
    SeriesConverges (fun n ↦ 1 / (n : ℝ) ^ p) 1 ↔ 1 < p := by
  sorry

/-- **Divergence of the harmonic series**: $\sum_{n=1}^\infty \frac{1}{n}$ diverges. -/
theorem harmonic_series_diverges :
    ¬ SeriesConverges (fun n ↦ 1 / (n : ℝ)) 1 := by
  sorry

/-- **Comparison Test for series**: if $0 \le a_n \le b_n$ for all $n \ge k$ and
$\sum_{n=k}^\infty b_n = T$ converges, then $\sum_{n=k}^\infty a_n$ converges to some $S \le T$. -/
theorem comparison_test_series {a b : ℕ → ℝ} {k : ℕ} {T : ℝ}
    (hle : ∀ n ≥ k, 0 ≤ a n ∧ a n ≤ b n)
    (hb : SeriesConvergesTo b k T) :
    ∃ S : ℝ, SeriesConvergesTo a k S ∧ S ≤ T := by
  sorry

/-- **Limit Comparison Test**: for $a_n \ge 0$ and $b_n > 0$ ($n \ge k$), comparing
$a_n / b_n$ as $n \to \infty$ relates the convergence of $\sum a_n$ and $\sum b_n$. -/
theorem limit_comparison_test {a b : ℕ → ℝ} {k : ℕ}
    (ha : ∀ n ≥ k, 0 ≤ a n) (hb : ∀ n ≥ k, 0 < b n) :
    (Tendsto (fun n ↦ a n / b n) atTop atTop → SeriesConverges a k → SeriesConverges b k) ∧
    (Tendsto (fun n ↦ a n / b n) atTop (nhds 0) → SeriesConverges b k → SeriesConverges a k) ∧
    (∀ r > 0, Tendsto (fun n ↦ a n / b n) atTop (nhds r) →
      (SeriesConverges a k ↔ SeriesConverges b k)) := by
  sorry

/-- **Ratio Test**: for $a_n > 0$ ($n \ge k$) with $a_{n+1}/a_n \to r \in \overline{\mathbb{R}}$,
if $r < 1$ then $\sum a_n$ converges; if $r > 1$ then $a_n \to \infty$ and $\sum a_n = \infty$. -/
theorem ratio_test {a : ℕ → ℝ} {k : ℕ} {r : EReal}
    (ha : ∀ n ≥ k, 0 < a n)
    (hlim : Tendsto (fun n ↦ ((a (n + 1) / a n : ℝ) : EReal)) atTop (nhds r)) :
    (r < 1 → SeriesConverges a k) ∧
    (1 < r → Tendsto a atTop atTop ∧ Tendsto (partialSumFrom a k) atTop atTop) := by
  sorry

/-- **Root Test**: for $a_n \ge 0$ ($n \ge k$) with $r = \limsup_{n \to \infty} a_n^{1/n}$,
if $r < 1$ then $\sum a_n$ converges; if $r > 1$ then $\sum a_n = \infty$ (and if
$\lim a_n^{1/n} = r > 1$, then $a_n \to \infty$). -/
theorem root_test {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ n ≥ k, 0 ≤ a n) :
    let r : EReal := Filter.limsup (fun n ↦ (((a n) ^ (1 / (n : ℝ)) : ℝ) : EReal)) atTop
    (r < 1 → SeriesConverges a k) ∧
    (1 < r → Tendsto (partialSumFrom a k) atTop atTop) ∧
    (∀ L : EReal, 1 < L →
      Tendsto (fun n ↦ (((a n) ^ (1 / (n : ℝ)) : ℝ) : EReal)) atTop (nhds L) →
      Tendsto a atTop atTop) := by
  sorry

/-- **Alternating Series Test (Leibniz's Test)**: if $\sum_{n=k}^\infty a_n$ is alternating with
$|a_n|$ decreasing and $|a_n| \to 0$, then the series converges to some $S$ with $|S| \le |a_k|$.
-/
theorem alternating_series_test {a : ℕ → ℝ} {k : ℕ}
    (halt : IsAlternatingFrom a k)
    (hanti : ∀ m n, k ≤ m → m ≤ n → |a n| ≤ |a m|)
    (hzero : Tendsto (fun n ↦ |a n|) atTop (nhds 0)) :
    ∃ S : ℝ, SeriesConvergesTo a k S ∧ |S| ≤ |a k| := by
  sorry

/-- **Absolute convergence implies convergence**: if $\sum_{n=k}^\infty |a_n| = S_{\text{abs}}$
converges, then $\sum_{n=k}^\infty a_n$ converges to some $S$ with $|S| \le S_{\text{abs}}$. -/
theorem abs_convergence_implies_convergence {a : ℕ → ℝ} {k : ℕ} {S_abs : ℝ}
    (habs : SeriesConvergesTo (fun n ↦ |a n|) k S_abs) :
    ∃ S : ℝ, SeriesConvergesTo a k S ∧ |S| ≤ S_abs := by
  sorry

/-- **Mertens' Theorem (Multiplication of series)**: if $\sum_{n=0}^\infty a_n = A$ converges
absolutely and $\sum_{n=0}^\infty b_n = B$ converges, then their Cauchy product
$c_n = \sum_{k=0}^n a_k b_{n-k}$ satisfies $\sum_{n=0}^\infty c_n = A B$. -/
theorem mertens_series_mul {a b : ℕ → ℝ} {A B : ℝ}
    (habs : SeriesConvergesAbs a 0)
    (ha : SeriesConvergesTo a 0 A)
    (hb : SeriesConvergesTo b 0 B) :
    SeriesConvergesTo (fun n ↦ ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) 0 (A * B) := by
  sorry

/-- **Fubini's Theorem for series**: if $\sum_{m=0}^\infty |a_{n,m}| = R_n$ converges for each $n$
and $\sum_{n=0}^\infty R_n$ converges, then every row sum, column sum, and iterated sum converges
and $\sum_{n=0}^\infty \sum_{m=0}^\infty a_{n,m} = \sum_{m=0}^\infty \sum_{n=0}^\infty a_{n,m}$.
-/
theorem fubini_series {a : ℕ → ℕ → ℝ} {R : ℕ → ℝ}
    (hrow_abs : ∀ n, SeriesConvergesTo (fun m ↦ |a n m|) 0 (R n))
    (hR : SeriesConverges R 0) :
    ∃ (rowSum colSum : ℕ → ℝ) (S : ℝ),
      (∀ n, SeriesConvergesTo (fun m ↦ a n m) 0 (rowSum n)) ∧
      (∀ m, SeriesConvergesTo (fun n ↦ a n m) 0 (colSum m)) ∧
      SeriesConvergesTo rowSum 0 S ∧
      SeriesConvergesTo colSum 0 S := by
  sorry

/-! ## Chapter 7: Sequences and Series of Functions -/

/-- Pointwise convergence of a sequence of functions $f_n \to g$ on $A$. -/
def ConvergesPointwiseOn (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ x ∈ A, Tendsto (fun n ↦ f n x) atTop (nhds (g x))

/-- Uniform convergence of a sequence of functions $f_n \to g$ on $A$. -/
def ConvergesUniformlyOn (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (A : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ n ≥ N, |f n x - g x| < ε

/-- Partial sum $\sum_{n=p}^\ell f_n(x)$ of a series of functions. -/
def funcSeriesPartialSum (f : ℕ → ℝ → ℝ) (p ℓ : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc p ℓ, f n x

/-- Uniform convergence of a series of functions $\sum_{n=p}^\infty f_n = g$ on $A$. -/
def FuncSeriesConvergesUniformlyOn (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (p : ℕ) (A : Set ℝ) : Prop :=
  ConvergesUniformlyOn (funcSeriesPartialSum f p) g A

/-- The $n$-th term $c_n (x - a)^n$ of a power series centered at $a$. -/
def powerSeriesTerm (c : ℕ → ℝ) (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  c n * (x - a) ^ n

/-- Radius of convergence $R = \left(\limsup_{n \to \infty} |c_n|^{1/n}\right)^{-1} \in [0, \infty]$
of a power series with coefficients $(c_n)$. -/
def radiusOfConvergence (c : ℕ → ℝ) : ENNReal :=
  (Filter.limsup (fun n ↦ ENNReal.ofReal (|c n| ^ (1 / (n : ℝ)))) atTop)⁻¹

/-- Coefficients of the quotient power series $(\sum a_n u^n) / (\sum b_n u^n)$,
defined recursively when $b_0 \ne 0$. -/
def divCoeffs (a b : ℕ → ℝ) : ℕ → ℝ := fun n ↦
  Nat.strongRecOn (motive := fun _ ↦ ℝ) n fun m ih ↦
    if m = 0 then a 0 / b 0
    else (a m - ∑ k : Fin m, ih k.1 k.2 * b (m - k.1)) / b 0

/-- Coefficient of $X^k$ in $\left(\sum_{n=1}^k a_n X^n\right)^m$, used in power series
composition. -/
def compInnerCoeff (a : ℕ → ℝ) (m k : ℕ) : ℝ :=
  ((∑ n ∈ Finset.Icc 1 k, Polynomial.C (a n) * Polynomial.X ^ n) ^ m).coeff k

/-- Coefficients of the composition of power series $\sum b_m (\sum_{n \ge 1} a_n u^n)^m$. -/
def compCoeffs (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), b m * compInnerCoeff a m k

/-- The $l$-th Taylor polynomial $T_{f, a, l}(x) = \sum_{n=0}^l \frac{f^{(n)}(a)}{n!}(x - a)^n$. -/
def taylorPoly (f : ℝ → ℝ) (a : ℝ) (l : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (l + 1), (iteratedDeriv n f a / (Nat.factorial n : ℝ)) * (x - a) ^ n

/-- Generalized binomial coefficient $\binom{p}{n} = \frac{p(p-1)\cdots(p-n+1)}{n!}$. -/
def genBinom (p : ℝ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, (p - (k : ℝ))) / (Nat.factorial n : ℝ)

/-- **Cauchy Criterion for pointwise convergence**: $(f_n)$ converges pointwise on $A$ iff
$(f_n(x))$ is a Cauchy sequence for every $x \in A$. -/
theorem cauchy_criterion_pointwise (f : ℕ → ℝ → ℝ) (A : Set ℝ) :
    (∃ g : ℝ → ℝ, ConvergesPointwiseOn f g A) ↔
      ∀ x ∈ A, IsCauchySeq (fun n ↦ f n x) := by
  sorry

/-- **Cauchy Criterion for uniform convergence of sequences**: $(f_n)$ converges uniformly on $A$
iff it is uniformly Cauchy on $A$. -/
theorem cauchy_criterion_uniform_seq (f : ℕ → ℝ → ℝ) (A : Set ℝ) :
    (∃ g : ℝ → ℝ, ConvergesUniformlyOn f g A) ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ x ∈ A, ∀ k ℓ : ℕ, N ≤ k → N ≤ ℓ → |f k x - f ℓ x| < ε := by
  sorry

/-- **Interchange of limits under uniform convergence**: if $f_n \to g$ uniformly on $A$, $a$ is
an accumulation point of $A$, and $\lim_{x \to a} f_n(x) = b_n$ for each $n$, then $(b_n)$
converges to a limit $L$ and $\lim_{x \to a} g(x) = L$. -/
theorem uniform_conv_limit_interchange {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : Set ℝ}
    {a : ℝ} {b : ℕ → ℝ}
    (hunif : ConvergesUniformlyOn f g A)
    (hacc : ClusterPt a (𝓟 (A \ {a})))
    (hlim : ∀ n, Tendsto (f n) (nhdsWithin a (A \ {a})) (nhds (b n))) :
    ∃ L : ℝ, Tendsto b atTop (nhds L) ∧ Tendsto g (nhdsWithin a (A \ {a})) (nhds L) := by
  sorry

/-- **Preservation of continuity under uniform convergence**: the uniform limit of continuous
functions on $A$ is continuous on $A$. -/
theorem uniform_conv_continuous {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {A : Set ℝ}
    (hunif : ConvergesUniformlyOn f g A)
    (hcont : ∀ n, ContinuousOn (f n) A) :
    ContinuousOn g A := by
  sorry

/-- **Interchange of uniform limit and Riemann integral**: if $f_n \to g$ uniformly on $[a, b]$
and each $f_n$ is integrable on $[a, b]$, then $g$ is integrable on $[a, b]$, the indefinite
integrals converge uniformly on $[a, b]$, and $\int_a^b f_n \to \int_a^b g$. -/
theorem uniform_conv_integration {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (hunif : ConvergesUniformlyOn f g (Icc a b))
    (hint : ∀ n, RiemannIntegrable (f n) a b) :
    RiemannIntegrable g a b ∧
    ConvergesUniformlyOn (fun n x ↦ riemannIntegral (f n) a x)
      (fun x ↦ riemannIntegral g a x) (Icc a b) ∧
    Tendsto (fun n ↦ riemannIntegral (f n) a b) atTop (nhds (riemannIntegral g a b)) := by
  sorry

/-- **Interchange of uniform limit and differentiation**: if $(f_n')$ converges uniformly to $h$
on $[a, b]$ and $(f_n(c))$ converges for some $c \in [a, b]$, then $(f_n)$ converges uniformly to
some differentiable $g$ on $[a, b]$ with $g' = h$. -/
theorem uniform_conv_differentiation {f f' : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {a b c L : ℝ}
    (hab : a < b) (hc : c ∈ Icc a b)
    (hderiv : ∀ n, ∀ x ∈ Icc a b, HasDerivWithinAt (f n) (f' n x) (Icc a b) x)
    (hunif : ConvergesUniformlyOn f' h (Icc a b))
    (hpt : Tendsto (fun n ↦ f n c) atTop (nhds L)) :
    ∃ g : ℝ → ℝ, ConvergesUniformlyOn f g (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt g (h x) (Icc a b) x := by
  sorry

/-- **Cauchy Criterion for uniform convergence of series**: $\sum_{n=p}^\infty f_n$ converges
uniformly on $A$ iff its finite tails are uniformly small on $A$. -/
theorem cauchy_criterion_uniform_series (f : ℕ → ℝ → ℝ) (p : ℕ) (A : Set ℝ) :
    (∃ g : ℝ → ℝ, FuncSeriesConvergesUniformlyOn f g p A) ↔
      ∀ ε > 0, ∃ N ≥ p, ∀ x ∈ A, ∀ ℓ m : ℕ, N ≤ ℓ → ℓ < m →
        |∑ n ∈ Finset.Icc (ℓ + 1) m, f n x| < ε := by
  sorry

/-- **Term-by-term limit and continuity of uniformly convergent series**: if $\sum f_n = g$
uniformly on $A$, then limits interchange with summation and continuity is preserved. -/
theorem uniform_conv_series_limit_and_continuous {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {p : ℕ} {A : Set ℝ}
    (hunif : FuncSeriesConvergesUniformlyOn f g p A) :
    (∀ (a : ℝ) (b : ℕ → ℝ), ClusterPt a (𝓟 (A \ {a})) →
      (∀ n ≥ p, Tendsto (f n) (nhdsWithin a (A \ {a})) (nhds (b n))) →
      ∃ L : ℝ, SeriesConvergesTo b p L ∧ Tendsto g (nhdsWithin a (A \ {a})) (nhds L)) ∧
    ((∀ n ≥ p, ContinuousOn (f n) A) → ContinuousOn g A) := by
  sorry

/-- **Term-by-term integration of uniformly convergent series**: if $\sum f_n = g$ uniformly on
$[a, b]$ and each $f_n$ is integrable on $[a, b]$, then $g$ is integrable and
$\sum \int_a^x f_n = \int_a^x g$ uniformly on $[a, b]$. -/
theorem uniform_conv_series_integration {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {p : ℕ} {a b : ℝ}
    (hunif : FuncSeriesConvergesUniformlyOn f g p (Icc a b))
    (hint : ∀ n ≥ p, RiemannIntegrable (f n) a b) :
    RiemannIntegrable g a b ∧
    FuncSeriesConvergesUniformlyOn (fun n x ↦ riemannIntegral (f n) a x)
      (fun x ↦ riemannIntegral g a x) p (Icc a b) := by
  sorry

/-- **Term-by-term differentiation of uniformly convergent series**: if $\sum f_n' = h$ uniformly
on $[a, b]$ and $\sum f_n(c)$ converges for some $c \in [a, b]$, then $\sum f_n$ converges
uniformly to some differentiable $g$ on $[a, b]$ with $g' = h$. -/
theorem uniform_conv_series_differentiation {f f' : ℕ → ℝ → ℝ} {h : ℝ → ℝ} {p : ℕ} {a b c : ℝ}
    (hab : a < b) (hc : c ∈ Icc a b)
    (hderiv : ∀ n ≥ p, ∀ x ∈ Icc a b, HasDerivWithinAt (f n) (f' n x) (Icc a b) x)
    (hunif : FuncSeriesConvergesUniformlyOn f' h p (Icc a b))
    (hpt : SeriesConverges (fun n ↦ f n c) p) :
    ∃ g : ℝ → ℝ, FuncSeriesConvergesUniformlyOn f g p (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt g (h x) (Icc a b) x := by
  sorry

/-- **Weierstrass M-Test**: if $|f_n(x)| \le M_n$ on $A$ for all $n \ge p$ and
$\sum_{n=p}^\infty M_n$ converges, then $\sum_{n=p}^\infty f_n$ converges uniformly on $A$. -/
theorem weierstrass_m_test {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {p : ℕ} {A : Set ℝ}
    (hbound : ∀ n ≥ p, ∀ x ∈ A, |f n x| ≤ M n)
    (hM : SeriesConverges M p) :
    ∃ g : ℝ → ℝ, FuncSeriesConvergesUniformlyOn f g p A := by
  sorry

/-- **Abel's Summation Formula (Summation by Parts)**: for $p \le \ell$,
$\sum_{n=p}^\ell a_n b_n = A_\ell b_\ell - \sum_{j=p}^{\ell-1} A_j (b_{j+1} - b_j)$ where
$A_j = \sum_{n=p}^j a_n$. -/
theorem abel_summation_formula (a b : ℕ → ℝ) {p ℓ : ℕ} (hpℓ : p ≤ ℓ) :
    ∑ n ∈ Finset.Icc p ℓ, a n * b n =
      partialSumFrom a p ℓ * b ℓ -
        ∑ j ∈ Finset.Ico p ℓ, partialSumFrom a p j * (b (j + 1) - b j) := by
  sorry

/-- **Radius and Interval of Convergence of a Power Series**: with
$R = (\limsup |c_n|^{1/n})^{-1}$, the power series $\sum c_n (x - a)^n$ diverges (with terms not
tending to $0$) for $|x - a| > R$, converges absolutely for $|x - a| < R$, and converges uniformly
on $[a - r, a + r]$ for every $0 < r < R$. -/
theorem power_series_radius_of_convergence (c : ℕ → ℝ) (a : ℝ) :
    let R := radiusOfConvergence c
    (∀ x : ℝ, R < ENNReal.ofReal |x - a| →
      ¬ Tendsto (fun n ↦ powerSeriesTerm c a n x) atTop (nhds 0) ∧
      ¬ SeriesConverges (fun n ↦ powerSeriesTerm c a n x) 0) ∧
    (∀ x : ℝ, ENNReal.ofReal |x - a| < R →
      SeriesConvergesAbs (fun n ↦ powerSeriesTerm c a n x) 0) ∧
    (∀ r : ℝ, 0 < r → ENNReal.ofReal r < R →
      ∃ g : ℝ → ℝ, FuncSeriesConvergesUniformlyOn (powerSeriesTerm c a) g 0
        (Icc (a - r) (a + r))) := by
  sorry

/-- **Abel's Theorem**: if a power series $\sum c_n (x - a)^n$ converges at $a + R$ ($R > 0$),
then it converges uniformly on $[a, a + R]$; if it converges at $a - R$, then it converges
uniformly on $[a - R, a]$. -/
theorem abel_theorem (c : ℕ → ℝ) (a : ℝ) {R : ℝ} (hR : 0 < R) :
    (SeriesConverges (fun n ↦ c n * R ^ n) 0 →
      ∃ g : ℝ → ℝ, FuncSeriesConvergesUniformlyOn (powerSeriesTerm c a) g 0 (Icc a (a + R))) ∧
    (SeriesConverges (fun n ↦ c n * (-R) ^ n) 0 →
      ∃ g : ℝ → ℝ, FuncSeriesConvergesUniformlyOn (powerSeriesTerm c a) g 0 (Icc (a - R) a)) := by
  sorry

/-- **Continuity of power series**: if $f(x) = \sum_{n=0}^\infty c_n (x - a)^n$ on an interval
$I$, then $f$ is continuous on $I$. -/
theorem power_series_continuous {c : ℕ → ℝ} {f : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    (hI : Convex ℝ I)
    (hf : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm c a n x) 0 (f x)) :
    ContinuousOn f I := by
  sorry

/-- **Addition and subtraction of power series**: if $f(x) = \sum a_n (x - a)^n$ and
$g(x) = \sum b_n (x - a)^n$ on $I$, then $f \pm g = \sum (a_n \pm b_n)(x - a)^n$ on $I$. -/
theorem power_series_add_sub {a_c b_c : ℕ → ℝ} {f g : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    (hf : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm a_c a n x) 0 (f x))
    (hg : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm b_c a n x) 0 (g x)) :
    (∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm (fun k ↦ a_c k + b_c k) a n x) 0
      (f x + g x)) ∧
    (∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm (fun k ↦ a_c k - b_c k) a n x) 0
      (f x - g x)) := by
  sorry

/-- **Multiplication of power series**: if $f(x) = \sum a_n (x - a)^n$ and
$g(x) = \sum b_n (x - a)^n$ on an open interval $I$ containing $a$, then
$f(x) g(x) = \sum c_n (x - a)^n$ on $I$ where $c_n = \sum_{k=0}^n a_k b_{n-k}$. -/
theorem power_series_mul {a_c b_c : ℕ → ℝ} {f g : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (ha : a ∈ I)
    (hf : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm a_c a n x) 0 (f x))
    (hg : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm b_c a n x) 0 (g x)) :
    ∀ x ∈ I, SeriesConvergesTo
      (fun n ↦ powerSeriesTerm (fun m ↦ ∑ k ∈ Finset.range (m + 1), a_c k * b_c (m - k)) a n x)
      0 (f x * g x) := by
  sorry

/-- **Term-by-term integration of power series**: if $f(x) = \sum_{n=0}^\infty c_n (x - a)^n$ on
an interval $I$ containing $a$, then for every $x \in I$,
$\int_a^x f(t)\,dt = \sum_{n=0}^\infty \frac{c_n}{n + 1} (x - a)^{n + 1}$. -/
theorem power_series_integration {c : ℕ → ℝ} {f : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (ha : a ∈ I)
    (hf : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm c a n x) 0 (f x)) :
    ∀ x ∈ I, SeriesConvergesTo
      (fun n ↦ (c n / ((n : ℝ) + 1)) * (x - a) ^ (n + 1)) 0 (riemannIntegral f a x) := by
  sorry

/-- **Term-by-term differentiation of power series**: if $f(x) = \sum_{n=0}^\infty c_n (x - a)^n$
on an open interval $I$ containing $a$, then $f$ is differentiable on $I$ and
$f'(x) = \sum_{n=1}^\infty n c_n (x - a)^{n - 1}$ for all $x \in I$. -/
theorem power_series_differentiation {c : ℕ → ℝ} {f : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (ha : a ∈ I)
    (hf : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm c a n x) 0 (f x)) :
    ∀ x ∈ I, ∃ f' : ℝ, HasDerivAt f f' x ∧
      SeriesConvergesTo (fun n ↦ (n : ℝ) * c n * (x - a) ^ (n - 1)) 1 f' := by
  sorry

/-- **Division of power series**: if $f(x) = \sum a_n (x - a)^n$ and $g(x) = \sum b_n (x - a)^n$
on an open interval $J \ni a$ with $b_0 \ne 0$, then on some open neighborhood $(a - r, a + r)$ of
$a$, $f(x) / g(x) = \sum c_n (x - a)^n$ where $c_n$ are the recursive quotient coefficients. -/
theorem power_series_division {a_c b_c : ℕ → ℝ} {f g : ℝ → ℝ} {a : ℝ} {J : Set ℝ}
    (hopen : IsOpen J) (hconv : Convex ℝ J) (ha : a ∈ J) (hb0 : b_c 0 ≠ 0)
    (hf : ∀ x ∈ J, SeriesConvergesTo (fun n ↦ powerSeriesTerm a_c a n x) 0 (f x))
    (hg : ∀ x ∈ J, SeriesConvergesTo (fun n ↦ powerSeriesTerm b_c a n x) 0 (g x)) :
    ∃ r > 0, Ioo (a - r) (a + r) ⊆ J ∧
      ∀ x ∈ Ioo (a - r) (a + r),
        g x ≠ 0 ∧ SeriesConvergesTo (fun n ↦ powerSeriesTerm (divCoeffs a_c b_c) a n x) 0
          (f x / g x) := by
  sorry

/-- **Composition of power series**: if $f(x) = \sum a_n (x - a)^n$ on an open interval $J \ni a$
and $g(y) = \sum b_m (y - f(a))^m$ on an open interval $K \ni f(a)$, then on some open
neighborhood $(a - r, a + r)$ of $a$, $g(f(x)) = \sum d_k (x - a)^k$ where $d_k$ are the
composition coefficients. -/
theorem power_series_composition {a_c b_c : ℕ → ℝ} {f g : ℝ → ℝ} {a : ℝ} {J K : Set ℝ}
    (hJopen : IsOpen J) (hJconv : Convex ℝ J) (ha : a ∈ J)
    (hKopen : IsOpen K) (hKconv : Convex ℝ K) (hfa : f a ∈ K)
    (hf : ∀ x ∈ J, SeriesConvergesTo (fun n ↦ powerSeriesTerm a_c a n x) 0 (f x))
    (hg : ∀ y ∈ K, SeriesConvergesTo (fun m ↦ powerSeriesTerm b_c (f a) m y) 0 (g y)) :
    ∃ r > 0, Ioo (a - r) (a + r) ⊆ J ∧ f '' Ioo (a - r) (a + r) ⊆ K ∧
      ∀ x ∈ Ioo (a - r) (a + r),
        SeriesConvergesTo (fun k ↦ powerSeriesTerm (compCoeffs a_c b_c) a k x) 0 (g (f x)) := by
  sorry

/-- **Uniqueness of power series (Taylor coefficients)**: if
$f(x) = \sum_{n=0}^\infty a_n (x - a)^n$ on an open interval $I$ containing $a$, then $f$ is
$C^\infty$ at $a$ and $a_n = \frac{f^{(n)}(a)}{n!}$ for every $n \in \mathbb{N}$. -/
theorem power_series_taylor_coeffs {a_c : ℕ → ℝ} {f : ℝ → ℝ} {a : ℝ} {I : Set ℝ}
    (hopen : IsOpen I) (hconv : Convex ℝ I) (ha : a ∈ I)
    (hf : ∀ x ∈ I, SeriesConvergesTo (fun n ↦ powerSeriesTerm a_c a n x) 0 (f x)) :
    ContDiffAt ℝ ∞ f a ∧
    ∀ n : ℕ, a_c n = iteratedDeriv n f a / (Nat.factorial n : ℝ) := by
  sorry

/-- **Taylor's Theorem (Lagrange Remainder)**: if $f$ is $(l + 1)$-times continuously
differentiable on an open interval $I$ containing $a$ and $x$, then there exists $c$ between $a$
and $x$ such that
$f(x) - T_{f, a, l}(x) = \frac{f^{(l + 1)}(c)}{(l + 1)!}(x - a)^{l + 1}$. -/
theorem taylor_theorem {f : ℝ → ℝ} {I : Set ℝ} {a x : ℝ} (l : ℕ)
    (hopen : IsOpen I) (hconv : Convex ℝ I) (ha : a ∈ I) (hx : x ∈ I)
    (hdiff : ContDiffOn ℝ (l + 1 : ℕ) f I) :
    ∃ c ∈ Set.uIcc a x,
      f x - taylorPoly f a l x =
        iteratedDeriv (l + 1) f c / (Nat.factorial (l + 1) : ℝ) * (x - a) ^ (l + 1) := by
  sorry

/-- **Taylor series for the exponential function**: for every $x \in \mathbb{R}$,
$e^x = \sum_{n=0}^\infty \frac{x^n}{n!}$. -/
theorem taylor_series_exp (x : ℝ) :
    SeriesConvergesTo (fun n ↦ x ^ n / (Nat.factorial n : ℝ)) 0 (Real.exp x) := by
  sorry

/-- **Taylor series for the sine function**: for every $x \in \mathbb{R}$,
$\sin x = \sum_{n=0}^\infty \frac{(-1)^n x^{2n + 1}}{(2n + 1)!}$. -/
theorem taylor_series_sin (x : ℝ) :
    SeriesConvergesTo (fun n ↦ (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (Nat.factorial (2 * n + 1) : ℝ))
      0 (Real.sin x) := by
  sorry

/-- **Binomial Series**: for every $p \in \mathbb{R}$ and $|x| < 1$,
$(1 + x)^p = \sum_{n=0}^\infty \binom{p}{n} x^n$. -/
theorem binomial_series (p : ℝ) {x : ℝ} (hx : |x| < 1) :
    SeriesConvergesTo (fun n ↦ genBinom p n * x ^ n) 0 ((1 + x) ^ p) := by
  sorry

end MATH148

end
