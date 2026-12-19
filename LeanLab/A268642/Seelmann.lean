import Mathlib

/-!
# OEIS A268642: Seelmann's sequence is a permutation

Seelmann's sequence starts with `a(1) = 1`. After that, `a(n + 1) = ⌈a(n) / 2⌉` unless this
value has already appeared, in which case `a(n + 1) = 3 a(n)`:
`1, 3, 2, 6, 18, 9, 5, 15, 8, 4, 12, 36, 108, 54, 27, …`

**Theorem (completely proved below, 0 `sorry`):** every positive integer appears in Seelmann's
sequence **exactly once** (`seelmann_injective` and `seelmann_surjective`).

## Proof overview

Let `H(t) = (t + 1) / 2 = ⌈t / 2⌉` and `S_n = {a(0), …, a(n)}` (`seelmannRev n`).

1. **Injectivity (`seelmann_injective`):** We prove by strong induction on `n` that `S_n` has no
   duplicates **and** is closed under division by `3` (`3y ∈ S_n → y ∈ S_n`):
   * At a `T`-step `a(n + 1) = 3 a(n)`, if `3 a(n) ∈ S_{n-1}` then `a(n) ∈ S_{n-1}` by closure of
     `S_{n-1}`, contradicting `Nodup`; and `a(n) ∈ S_n` preserves closure.
   * At an `H`-step `a(n + 1) = H(a(n)) = 3y`, trace back the maximal `H`-run to its starting
     `T`-step `a(m) = 3 z` (`z = a(m - 1)`), giving `H^k(3 z) = 3 y` with `(m - 1) + k = n`.
     From the exact interval characterization `H^k(t) = y ↔ (y - 1) 2^k < t ≤ y 2^k`, we get
     `H^k(z) = y`, and forward `H`-closure (`u ∈ S_r → H^k(u) ∈ S_{r+k}`) gives `y ∈ S_n`.
2. **Surjectivity (`seelmann_surjective`):** Suppose `m ≥ 2` never appears. Then the entire binary
   cone `⋃_k ((m - 1) 2^k, m 2^k]` is disjoint from the range of `seelmann`. By injectivity,
   `a(n) ≥ M` for all `n ≥ N₀` (for any chosen `M`), and there are infinitely many `T`-steps.
   Along each `H`-run ending at `v ≥ M`, `1 ≤ 2^h v / x < M / (M - 1)`. Hence across `R`
   consecutive `T`-steps `t₀ < t₁ < … < t_R` (with `t₀ ≥ N₀`),
   `1 ≤ 2^{H_j} a(t_j) / (3^j a(t₀)) < (M / (M - 1))^R`.
   By Dirichlet pigeonhole on the irrational rotation `α = log 3 / log 2`, a fixed `R` (depending
   only on `m`) forces some `j ≤ R` and `L ∈ ℤ` with `(m - 1) 2^L < 3^j a(t₀) ≤ (m / c) 2^L`;
   taking `(M / (M - 1))^R ≤ c` lands `a(t_j)` inside the forbidden cone, contradiction.

## References
* [OEIS A268642](https://oeis.org/A268642)
-/

namespace LeanLab.A268642

/-- The terms `a(n + 1), a(n), …, a(1)` of Seelmann's sequence, newest first. -/
def seelmannRev : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let l := seelmannRev n
    let x := l.headD 1
    (if (x + 1) / 2 ∈ l then 3 * x else (x + 1) / 2) :: l

/-- Seelmann's sequence, indexed from `0`: `seelmann n = a(n + 1)`. -/
def seelmann (n : ℕ) : ℕ :=
  (seelmannRev n).headD 1

/-! ### Sanity checks against the OEIS data -/

#guard (List.range 33).map seelmann ==
  [1, 3, 2, 6, 18, 9, 5, 15, 8, 4, 12, 36, 108, 54, 27, 14, 7, 21, 11, 33, 17, 51, 26, 13,
    39, 20, 10, 30, 90, 45, 23, 69, 35]

/-! ### Basic structural lemmas -/

/-- Ceiling halving operation `H(t) = ⌈t / 2⌉ = (t + 1) / 2`. -/
def halfCeil (t : ℕ) : ℕ := (t + 1) / 2

private theorem seelmannRev_succ (n : ℕ) :
    seelmannRev (n + 1) = seelmann (n + 1) :: seelmannRev n := by
  simp [seelmann, seelmannRev]

private theorem seelmann_step (n : ℕ) :
    seelmann (n + 1) =
      if halfCeil (seelmann n) ∈ seelmannRev n then 3 * seelmann n
      else halfCeil (seelmann n) := by
  simp [seelmann, seelmannRev, halfCeil]

private theorem seelmann_zero : seelmann 0 = 1 := rfl

private theorem mem_seelmannRev_iff {n x : ℕ} :
    x ∈ seelmannRev n ↔ ∃ k ≤ n, seelmann k = x := by
  induction n with
  | zero =>
    simp only [seelmannRev, List.mem_singleton, Nat.le_zero, exists_eq_left, seelmann_zero]
    exact eq_comm
  | succ n ih =>
    rw [seelmannRev_succ, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hkn, rfl⟩)
      · exact ⟨n + 1, le_rfl, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, by omega, rfl⟩

private theorem seelmann_mem_seelmannRev (n : ℕ) : seelmann n ∈ seelmannRev n :=
  mem_seelmannRev_iff.mpr ⟨n, le_rfl, rfl⟩

private theorem seelmannRev_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ seelmannRev m) :
    x ∈ seelmannRev n := by
  obtain ⟨k, hkm, rfl⟩ := mem_seelmannRev_iff.mp hx
  exact mem_seelmannRev_iff.mpr ⟨k, le_trans hkm hmn, rfl⟩

/-! ### Warm-up: positivity -/

/-- Every term is positive. -/
theorem seelmann_pos (n : ℕ) : 0 < seelmann n := by
  induction n with
  | zero => simp [seelmann_zero]
  | succ n ih =>
    rw [seelmann_step]
    split_ifs
    · omega
    · simp only [halfCeil]; omega

/-! ### Part 1: Injectivity via division-by-3 closure of `seelmannRev n` -/

private theorem halfCeil_pos {t : ℕ} (ht : 0 < t) : 0 < halfCeil t := by
  simp only [halfCeil]; omega

private theorem halfCeil_iter_pos (k : ℕ) {t : ℕ} (ht : 0 < t) : 0 < halfCeil^[k] t := by
  induction k generalizing t with
  | zero => exact ht
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (halfCeil_pos ht)

private theorem halfCeil_iter_one (k : ℕ) : halfCeil^[k] 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private theorem halfCeil_iter_iff (k : ℕ) {t y : ℕ} (ht : 0 < t) (hy : 0 < y) :
    halfCeil^[k] t = y ↔ (y - 1) * 2 ^ k < t ∧ t ≤ y * 2 ^ k := by
  induction k generalizing t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (halfCeil_pos ht)]
    simp only [halfCeil, pow_succ]
    have h1 : (y - 1) * (2 ^ k * 2) = 2 * ((y - 1) * 2 ^ k) := by ring
    have h2 : y * (2 ^ k * 2) = 2 * (y * 2 ^ k) := by ring
    omega

private theorem halfCeil_iter_div_three (k : ℕ) {z y : ℕ} (hz : 0 < z) (hy : 0 < y)
    (h : halfCeil^[k] (3 * z) = 3 * y) : halfCeil^[k] z = y := by
  rw [halfCeil_iter_iff k (by omega) (by omega)] at h
  rw [halfCeil_iter_iff k hz hy]
  have h1 : 3 * ((y - 1) * 2 ^ k) ≤ (3 * y - 1) * 2 ^ k := by
    have : 3 * (y - 1) ≤ 3 * y - 1 := by omega
    calc
      3 * ((y - 1) * 2 ^ k) = (3 * (y - 1)) * 2 ^ k := by ring
      _ ≤ (3 * y - 1) * 2 ^ k := Nat.mul_le_mul_right _ this
  have h2 : 3 * (y * 2 ^ k) = (3 * y) * 2 ^ k := by ring
  omega

private theorem halfCeil_mem_seelmannRev_succ (j : ℕ) :
    halfCeil (seelmann j) ∈ seelmannRev (j + 1) := by
  by_cases h : halfCeil (seelmann j) ∈ seelmannRev j
  · exact seelmannRev_mono (Nat.le_succ j) h
  · have hstep : seelmann (j + 1) = halfCeil (seelmann j) := by
      simp [seelmann_step, h]
    rw [← hstep]
    exact seelmann_mem_seelmannRev (j + 1)

private theorem halfCeil_iter_mem {r k n u : ℕ} (hrk : r + k ≤ n) (hu : u ∈ seelmannRev r) :
    halfCeil^[k] u ∈ seelmannRev n := by
  induction k generalizing n with
  | zero =>
    exact seelmannRev_mono (by omega) hu
  | succ k ih =>
    have hprev : halfCeil^[k] u ∈ seelmannRev (r + k) := ih (le_rfl)
    obtain ⟨j, hj, hjeq⟩ := mem_seelmannRev_iff.mp hprev
    rw [Function.iterate_succ_apply', ← hjeq]
    exact seelmannRev_mono (by omega) (halfCeil_mem_seelmannRev_succ j)

/-- Every term `seelmann j > 1` is reached by a run of `H`-steps from some earlier `T`-step
`seelmann m = 3 * seelmann (m - 1)` (`1 ≤ m ≤ j`). -/
private theorem exists_triple_ancestor : ∀ j, 1 < seelmann j →
    ∃ m ≤ j, 1 ≤ m ∧ seelmann m = 3 * seelmann (m - 1) ∧
      halfCeil^[j - m] (seelmann m) = seelmann j
  | 0, h => by simp [seelmann_zero] at h
  | j + 1, h => by
    by_cases hmem : halfCeil (seelmann j) ∈ seelmannRev j
    · refine ⟨j + 1, le_rfl, by omega, ?_, by simp⟩
      simp [seelmann_step, hmem]
    · have hstep : seelmann (j + 1) = halfCeil (seelmann j) := by
        simp [seelmann_step, hmem]
      have hj1 : 1 < seelmann j := by
        simp only [hstep, halfCeil] at h
        omega
      obtain ⟨m, hmj, hm1, hm3, hrun⟩ := exists_triple_ancestor j hj1
      refine ⟨m, by omega, hm1, hm3, ?_⟩
      have hsub : j + 1 - m = (j - m) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply', hrun, hstep]

/-- **Core Invariant:** Every prefix `seelmannRev n` is duplicate-free (`Nodup`) AND closed under
division by `3` (`3 * y ∈ seelmannRev n → y ∈ seelmannRev n`). -/
private theorem seelmannRev_invariant : ∀ n,
    (seelmannRev n).Nodup ∧ ∀ y, 0 < y → 3 * y ∈ seelmannRev n → y ∈ seelmannRev n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      refine ⟨by simp [seelmannRev], fun y hy hmem ↦ ?_⟩
      simp only [seelmannRev, List.mem_singleton] at hmem
      omega
    | succ n =>
      obtain ⟨hnd_n, hdiv_n⟩ := ih n (Nat.lt_succ_self n)
      by_cases hmem : halfCeil (seelmann n) ∈ seelmannRev n
      · -- `T`-step: `seelmann (n + 1) = 3 * seelmann n`
        have hstep : seelmann (n + 1) = 3 * seelmann n := by
          simp [seelmann_step, hmem]
        have hnotmem : 3 * seelmann n ∉ seelmannRev n := by
          cases n with
          | zero =>
            simp [seelmannRev, seelmann_zero]
          | succ n' =>
            rw [seelmannRev_succ, List.mem_cons]
            push Not
            refine ⟨by have := seelmann_pos (n' + 1); omega, fun h3in ↦ ?_⟩
            have hdiv_prev := (ih n' (by omega)).2
            have hxin : seelmann (n' + 1) ∈ seelmannRev n' :=
              hdiv_prev (seelmann (n' + 1)) (seelmann_pos _) h3in
            rw [seelmannRev_succ, List.nodup_cons] at hnd_n
            exact hnd_n.1 hxin
        rw [seelmannRev_succ, hstep]
        refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnd_n⟩, fun y hy h3y ↦ ?_⟩
        rw [List.mem_cons] at h3y ⊢
        rcases h3y with heq | hin
        · have hyx : y = seelmann n := by omega
          exact Or.inr (hyx ▸ seelmann_mem_seelmannRev n)
        · exact Or.inr (hdiv_n y hy hin)
      · -- `H`-step: `seelmann (n + 1) = halfCeil (seelmann n)`
        have hstep : seelmann (n + 1) = halfCeil (seelmann n) := by
          simp [seelmann_step, hmem]
        rw [seelmannRev_succ, hstep]
        refine ⟨List.nodup_cons.mpr ⟨hmem, hnd_n⟩, fun y hy h3y ↦ ?_⟩
        rw [List.mem_cons] at h3y ⊢
        rcases h3y with heq | hin
        · right
          have hgt1 : 1 < seelmann (n + 1) := by rw [hstep, ← heq]; omega
          obtain ⟨m, hmn, hm1, hm3, hrun⟩ := exists_triple_ancestor (n + 1) hgt1
          rw [hm3, hstep, ← heq] at hrun
          have hy_eq : halfCeil^[n + 1 - m] (seelmann (m - 1)) = y :=
            halfCeil_iter_div_three (n + 1 - m) (seelmann_pos _) hy hrun
          rw [← hy_eq]
          exact halfCeil_iter_mem (r := m - 1) (k := n + 1 - m) (by omega)
            (seelmann_mem_seelmannRev (m - 1))
        · exact Or.inr (hdiv_n y hy hin)

/-- **Conjecture (part 1, proved):** no value is repeated in Seelmann's sequence. -/
theorem seelmann_injective : Function.Injective seelmann := by
  intro i j hij
  wlog hle : i ≤ j generalizing i j
  · exact (this hij.symm (by omega)).symm
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have hnd := (seelmannRev_invariant j).1
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [seelmannRev_succ, List.nodup_cons] at hnd
    have hmem : seelmann (j' + 1) ∈ seelmannRev j' := by
      rw [← hij]
      exact mem_seelmannRev_iff.mpr ⟨i, by omega, rfl⟩
    exact hnd.1 hmem

/-! ### Part 2: Surjectivity via forbidden binary cone & irrational rotation `log₂ 3` -/

/-- By injectivity, `seelmann n` eventually exceeds every bound `M`. -/
private theorem exists_eventually_ge (M : ℕ) : ∃ N₀, ∀ n ≥ N₀, M ≤ seelmann n := by
  induction M with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨N₁, hN₁⟩ := ih
    by_cases hex : ∃ k, seelmann k = M
    · obtain ⟨k, hk⟩ := hex
      refine ⟨max N₁ (k + 1), fun n hn ↦ ?_⟩
      have hge := hN₁ n (le_trans (le_max_left _ _) hn)
      have hne : seelmann n ≠ M := fun heq ↦ by
        have hnk : n = k := seelmann_injective (heq.trans hk.symm)
        have : k + 1 ≤ n := le_trans (le_max_right _ _) hn
        omega
      omega
    · refine ⟨N₁, fun n hn ↦ ?_⟩
      have hge := hN₁ n hn
      have hne : seelmann n ≠ M := fun heq ↦ hex ⟨n, heq⟩
      omega

/-- There are infinitely many `T`-steps (for every `n₀`, some `t ≥ n₀` takes a `T`-step). -/
private theorem exists_triple_step_ge (n₀ : ℕ) :
    ∃ t ≥ n₀, halfCeil (seelmann t) ∈ seelmannRev t := by
  by_contra hall
  push Not at hall
  have hrun : ∀ k, seelmann (n₀ + k) = halfCeil^[k] (seelmann n₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hnot := hall (n₀ + k) (by omega)
      rw [← Nat.add_assoc, seelmann_step]
      simp only [hnot, ↓reduceIte]
      rw [Function.iterate_succ_apply', ih]
  let k := max 1 (seelmann n₀)
  have hle_pow : seelmann n₀ ≤ 2 ^ k := by
    have hlt : seelmann n₀ < 2 ^ (seelmann n₀) := Nat.lt_two_pow_self
    exact le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have h1 : halfCeil^[k] (seelmann n₀) = 1 := by
    rw [halfCeil_iter_iff k (seelmann_pos n₀) (by norm_num)]
    exact ⟨by simp [seelmann_pos n₀], by simpa using hle_pow⟩
  have heq : seelmann (n₀ + k) = seelmann 0 := by rw [hrun k, h1, seelmann_zero]
  have h0 : n₀ + k = 0 := seelmann_injective heq
  have hk1 : 1 ≤ k := le_max_left _ _
  omega

/-- Next index `≥ n₀` at which Seelmann's sequence takes a `T`-step. -/
private noncomputable def nextTriple (n₀ : ℕ) : ℕ :=
  Nat.find (exists_triple_step_ge n₀)

private theorem nextTriple_ge (n₀ : ℕ) : n₀ ≤ nextTriple n₀ :=
  (Nat.find_spec (exists_triple_step_ge n₀)).1

private theorem nextTriple_is_triple (n₀ : ℕ) :
    halfCeil (seelmann (nextTriple n₀)) ∈ seelmannRev (nextTriple n₀) :=
  (Nat.find_spec (exists_triple_step_ge n₀)).2

private theorem nextTriple_min {n₀ j : ℕ} (h1 : n₀ ≤ j) (h2 : j < nextTriple n₀) :
    halfCeil (seelmann j) ∉ seelmannRev j := by
  have hnot := Nat.find_min (exists_triple_step_ge n₀) h2
  intro hmem
  exact hnot ⟨h1, hmem⟩

/-- Sequence of consecutive `T`-step indices starting from `N₀`. -/
private noncomputable def tSeq (N₀ : ℕ) : ℕ → ℕ
  | 0 => nextTriple N₀
  | r + 1 => nextTriple (tSeq N₀ r + 1)

private theorem tSeq_ge (N₀ : ℕ) : ∀ r, N₀ ≤ tSeq N₀ r
  | 0 => nextTriple_ge N₀
  | r + 1 => le_trans (tSeq_ge N₀ r) (le_trans (Nat.le_succ _) (nextTriple_ge _))

private theorem tSeq_is_triple (N₀ r : ℕ) :
    halfCeil (seelmann (tSeq N₀ r)) ∈ seelmannRev (tSeq N₀ r) := by
  cases r <;> exact nextTriple_is_triple _

private theorem tSeq_step_H_run (N₀ r : ℕ) :
    seelmann (tSeq N₀ (r + 1)) =
      halfCeil^[tSeq N₀ (r + 1) - (tSeq N₀ r + 1)] (3 * seelmann (tSeq N₀ r)) := by
  have h1 : seelmann (tSeq N₀ r + 1) = 3 * seelmann (tSeq N₀ r) := by
    simp [seelmann_step, tSeq_is_triple N₀ r]
  have hle : tSeq N₀ r + 1 ≤ tSeq N₀ (r + 1) := nextTriple_ge (tSeq N₀ r + 1)
  have hrun : ∀ k, tSeq N₀ r + 1 + k ≤ tSeq N₀ (r + 1) →
      seelmann (tSeq N₀ r + 1 + k) = halfCeil^[k] (seelmann (tSeq N₀ r + 1)) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : tSeq N₀ r + 1 + k < nextTriple (tSeq N₀ r + 1) := by
        change tSeq N₀ r + 1 + k < tSeq N₀ (r + 1)
        omega
      have hnot := nextTriple_min (n₀ := tSeq N₀ r + 1) (by omega) hlt
      rw [← Nat.add_assoc, seelmann_step]
      simp only [hnot, ↓reduceIte]
      rw [Function.iterate_succ_apply', ih (by omega)]
  have := hrun (tSeq N₀ (r + 1) - (tSeq N₀ r + 1)) (by omega)
  have heq : tSeq N₀ r + 1 + (tSeq N₀ (r + 1) - (tSeq N₀ r + 1)) = tSeq N₀ (r + 1) := by omega
  rw [heq, h1] at this
  exact this

/-- Single-run multiplicative drift bound: if `v = H^h(x)` with `v ≥ M ≥ 2`, then
`x ≤ 2^h * v < x * (M / (M - 1))`. -/
private theorem halfCeil_run_bounds' {x h M : ℕ} (hx : 0 < x) (hM : 2 ≤ M)
    (hv : M ≤ halfCeil^[h] x) :
    (x : ℝ) ≤ (2 : ℝ) ^ h * (halfCeil^[h] x : ℝ) ∧
    (2 : ℝ) ^ h * (halfCeil^[h] x : ℝ) < (x : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) := by
  set v := halfCeil^[h] x
  have hv_pos : 0 < v := by omega
  have hiff := (halfCeil_iter_iff h hx hv_pos).mp rfl
  have hle_R : (x : ℝ) ≤ (2 : ℝ) ^ h * (v : ℝ) := by
    exact_mod_cast (by linarith [hiff.2] : x ≤ 2 ^ h * v)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hv1_pos : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (le_trans hM hv)
    linarith
  have hlt_R : ((v : ℝ) - 1) * (2 : ℝ) ^ h < (x : ℝ) := by
    have h1 : (((v - 1) * 2 ^ h : ℕ) : ℝ) < (x : ℝ) := by exact_mod_cast hiff.1
    have hv1 : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
      have hv1' : 1 ≤ v := by omega
      simpa using Nat.cast_sub hv1'
    push_cast at h1
    rw [hv1] at h1
    exact h1
  have hfrac : (v : ℝ) / ((v : ℝ) - 1) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
    rw [div_le_div_iff₀ hv1_pos hM1_pos]
    have hvM : (M : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    nlinarith
  have hstep1 : (2 : ℝ) ^ h * (v : ℝ) < (x : ℝ) * ((v : ℝ) / ((v : ℝ) - 1)) := by
    rw [mul_div_assoc', lt_div_iff₀ hv1_pos]
    have hv_posR : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv_pos
    nlinarith
  have hstep2 : (x : ℝ) * ((v : ℝ) / ((v : ℝ) - 1)) ≤ (x : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg x)
  exact ⟨hle_R, lt_of_lt_of_le hstep1 hstep2⟩

/-- Cumulative drift bound across `j` consecutive `T`-steps starting at `tSeq N₀ 0`. -/
private theorem tSeq_drift {N₀ M : ℕ} (hM : 2 ≤ M)
    (hge : ∀ n ≥ N₀, M ≤ seelmann n) (j : ℕ) :
    ∃ H_j : ℕ,
      (3 : ℝ) ^ j * (seelmann (tSeq N₀ 0) : ℝ) ≤ (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) ∧
      (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) ≤
        (3 : ℝ) ^ j * (seelmann (tSeq N₀ 0) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) ^ j := by
  induction j with
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨H_j, hlo, hhi⟩ := ih
    let h := tSeq N₀ (j + 1) - (tSeq N₀ j + 1)
    have hrun := tSeq_step_H_run N₀ j
    have hv : M ≤ halfCeil^[h] (3 * seelmann (tSeq N₀ j)) := by
      rw [← hrun]
      exact hge _ (tSeq_ge N₀ (j + 1))
    obtain ⟨hb1, hb2⟩ := halfCeil_run_bounds' (by have := seelmann_pos (tSeq N₀ j); omega) hM hv
    rw [← hrun] at hb1 hb2
    refine ⟨H_j + h, ?_, ?_⟩
    · have h2pow : (2 : ℝ) ^ (H_j + h) * (seelmann (tSeq N₀ (j + 1)) : ℝ) =
          (2 : ℝ) ^ H_j * ((2 : ℝ) ^ h * (seelmann (tSeq N₀ (j + 1)) : ℝ)) := by
        rw [pow_add]; ring
      rw [h2pow]
      have h1 : (2 : ℝ) ^ H_j * ((3 * seelmann (tSeq N₀ j) : ℕ) : ℝ) ≤
          (2 : ℝ) ^ H_j * ((2 : ℝ) ^ h * (seelmann (tSeq N₀ (j + 1)) : ℝ)) :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
      have h2 : (3 : ℝ) ^ (j + 1) * (seelmann (tSeq N₀ 0) : ℝ) ≤
          (2 : ℝ) ^ H_j * ((3 * seelmann (tSeq N₀ j) : ℕ) : ℝ) := by
        push_cast
        rw [pow_succ]
        linarith
      exact le_trans h2 h1
    · have h2pow : (2 : ℝ) ^ (H_j + h) * (seelmann (tSeq N₀ (j + 1)) : ℝ) =
          (2 : ℝ) ^ H_j * ((2 : ℝ) ^ h * (seelmann (tSeq N₀ (j + 1)) : ℝ)) := by
        rw [pow_add]; ring
      rw [h2pow]
      have h1 : (2 : ℝ) ^ H_j * ((2 : ℝ) ^ h * (seelmann (tSeq N₀ (j + 1)) : ℝ)) ≤
          (2 : ℝ) ^ H_j * (((3 * seelmann (tSeq N₀ j) : ℕ) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left (le_of_lt hb2) (by positivity)
      have hM_ratio_nonneg : (0 : ℝ) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
        have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        exact div_nonneg (by linarith) (by linarith)
      have h2 : (2 : ℝ) ^ H_j *
            (((3 * seelmann (tSeq N₀ j) : ℕ) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1))) ≤
          (3 : ℝ) ^ (j + 1) * (seelmann (tSeq N₀ 0) : ℝ) *
            ((M : ℝ) / ((M : ℝ) - 1)) ^ (j + 1) := by
        push_cast
        have hrew : (2 : ℝ) ^ H_j * (3 * (seelmann (tSeq N₀ j) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1))) =
            ((2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ)) * (3 * ((M : ℝ) / ((M : ℝ) - 1))) := by
          ring
        rw [hrew]
        have hrhs : (3 : ℝ) ^ (j + 1) * (seelmann (tSeq N₀ 0) : ℝ) *
              ((M : ℝ) / ((M : ℝ) - 1)) ^ (j + 1) =
            ((3 : ℝ) ^ j * (seelmann (tSeq N₀ 0) : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) ^ j) *
              (3 * ((M : ℝ) / ((M : ℝ) - 1))) := by
          rw [pow_succ, pow_succ]; ring
        rw [hrhs]
        exact mul_le_mul_of_nonneg_right hhi (by positivity)
      exact le_trans h1 h2

/-- `Real.log 3 / Real.log 2` is irrational (`2^a ≠ 3^b` for positive integers `a, b`). -/
private theorem log2_three_ne_rat (q : ℕ) (hq : 0 < q) (p : ℤ) :
    (q : ℝ) * (Real.log 3 / Real.log 2) ≠ (p : ℝ) := by
  intro heq
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (q : ℝ) * Real.log 3 = (p : ℝ) * Real.log 2 := by
    rwa [mul_div_assoc', div_eq_iff (ne_of_gt hlog2_pos)] at heq
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    nlinarith
  have hp_int : 0 < p := by exact_mod_cast hp_pos
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = (k : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg (le_of_lt hp_int)).symm⟩
  have hpowR : (3 : ℝ) ^ q = (2 : ℝ) ^ k := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [Real.log_pow, Real.log_pow]
    simpa using hmul
  have hpowN : 3 ^ q = 2 ^ k := by exact_mod_cast hpowR
  have hk_pos : 0 < k := by exact_mod_cast hp_int
  have h2dvd : 2 ∣ 3 ^ q := hpowN ▸ dvd_pow_self 2 (Nat.ne_of_gt hk_pos)
  have hodd : ¬ 2 ∣ 3 ^ q := by
    rw [Nat.Prime.dvd_iff_not_coprime Nat.prime_two]
    exact not_not.mpr (Nat.Coprime.pow_right q (by decide))
  exact hodd h2dvd

/-- Uniform pigeonhole hitting lemma for the irrational rotation `α = log 3 / log 2`:
for every `δ > 0`, there exists `R : ℕ` such that for **any** `x₀, a ∈ ℝ`, some `j ≤ R` and
`L ∈ ℤ` satisfy `a < x₀ + j * α - L < a + δ`. -/
private theorem exists_rotation_hit {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ x₀ a : ℝ, ∃ j ≤ R, ∃ L : ℤ,
      a < x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ) ∧
      x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ) < a + δ := by
  set α : ℝ := Real.log 3 / Real.log 2
  -- Step 1: Dirichlet pigeonhole gives `q ≥ 1` and `m₀ ∈ ℤ` with `0 < |q * α - m₀| < δ`.
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < 1 / δ := one_div_pos.mpr hδ
    exact_mod_cast lt_trans this hK
  let f : Fin (K + 1) → Fin K := fun i ↦
    ⟨Nat.floor ((K : ℝ) * Int.fract ((i : ℕ) * α)), by
      have hlt : (K : ℝ) * Int.fract ((i : ℕ) * α) < (K : ℝ) := by
        have h1 := Int.fract_lt_one ((i : ℕ) * α)
        have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
        nlinarith
      exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))).mpr hlt⟩
  have hcard : Fintype.card (Fin K) < Fintype.card (Fin (K + 1)) := by simp
  obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne_val : (i₁ : ℕ) ≠ (i₂ : ℕ) := fun h ↦ hne (Fin.ext h)
  -- Ensure `r₁ < r₂`
  obtain ⟨r₁, r₂, hlt_r, hfloor_eq⟩ : ∃ r₁ r₂ : ℕ, r₁ < r₂ ∧
      Nat.floor ((K : ℝ) * Int.fract ((r₁ : ℝ) * α)) =
      Nat.floor ((K : ℝ) * Int.fract ((r₂ : ℝ) * α)) := by
    rcases lt_or_gt_of_ne hne_val with h | h
    · exact ⟨i₁, i₂, h, congrArg Fin.val hfeq⟩
    · exact ⟨i₂, i₁, h, (congrArg Fin.val hfeq).symm⟩
  set q : ℕ := r₂ - r₁
  have hq_pos : 0 < q := by omega
  set m₀ : ℤ := Int.floor ((r₂ : ℝ) * α) - Int.floor ((r₁ : ℝ) * α)
  set β : ℝ := (q : ℝ) * α - (m₀ : ℝ)
  have hβ_eq : β = Int.fract ((r₂ : ℝ) * α) - Int.fract ((r₁ : ℝ) * α) := by
    simp only [β, m₀, Int.fract, Int.cast_sub]
    have hqR : (q : ℝ) = (r₂ : ℝ) - (r₁ : ℝ) := Nat.cast_sub (le_of_lt hlt_r)
    rw [hqR]
    ring
  have hβ_ne : β ≠ 0 := fun h0 ↦ log2_three_ne_rat q hq_pos m₀ (sub_eq_zero.mp h0)
  have hβ_abs_lt : |β| < δ := by
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hlo₁ : (Nat.floor ((K : ℝ) * Int.fract ((r₁ : ℝ) * α)) : ℝ) ≤
        (K : ℝ) * Int.fract ((r₁ : ℝ) * α) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
    have hhi₁ : (K : ℝ) * Int.fract ((r₁ : ℝ) * α) <
        (Nat.floor ((K : ℝ) * Int.fract ((r₁ : ℝ) * α)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hlo₂ : (Nat.floor ((K : ℝ) * Int.fract ((r₂ : ℝ) * α)) : ℝ) ≤
        (K : ℝ) * Int.fract ((r₂ : ℝ) * α) :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (Int.fract_nonneg _))
    have hhi₂ : (K : ℝ) * Int.fract ((r₂ : ℝ) * α) <
        (Nat.floor ((K : ℝ) * Int.fract ((r₂ : ℝ) * α)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [hfloor_eq] at hlo₁ hhi₁
    have hKβ : |(K : ℝ) * β| < 1 := by
      rw [hβ_eq, abs_lt]
      constructor <;> linarith
    have h1 : (K : ℝ) * |β| < 1 := by
      rwa [abs_mul, abs_of_pos hKR] at hKβ
    have hinv : 1 / (K : ℝ) < δ := by
      rw [div_lt_iff₀ hKR]
      have := (div_lt_iff₀ hδ).mp hK
      linarith
    have h2 : |β| < 1 / (K : ℝ) := by
      rw [lt_div_iff₀ hKR]
      linarith
    exact lt_trans h2 hinv
  -- Step 2: Stepping by `β` with `0 < |β| < δ` for `N` steps hits any interval `(a, a + δ) mod 1`!
  have hβ_pos_abs : 0 < |β| := abs_pos.mpr hβ_ne
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |β|)
  refine ⟨N * q, fun x₀ a ↦ ?_⟩
  -- Pick `c ∈ (a, a + δ)` and walk `s * β` from `x₀` to land inside `(a, a + δ) + L`!
  rcases lt_or_gt_of_ne hβ_ne with hβ_neg | hβ_pos
  · -- `β < 0`, so `0 < -β < δ`: choose integer `L` so `a + L < x₀ ≤ a + L + 1`
    set L : ℤ := Int.ceil (x₀ - a) - 1
    have hdiff_gt : 0 < x₀ - (a + (L : ℝ)) := by
      simp only [L, Int.cast_sub, Int.cast_one]
      have := Int.ceil_lt_add_one (x₀ - a)
      linarith
    have hdiff_le : x₀ - (a + (L : ℝ)) ≤ 1 := by
      simp only [L, Int.cast_sub, Int.cast_one]
      have := Int.le_ceil (x₀ - a)
      linarith
    -- Pick `s = Nat.floor ((x₀ - (a + L)) / (-β))`!
    have hneg_pos : 0 < -β := by linarith
    have hneg_lt : -β < δ := by rwa [abs_of_neg hβ_neg] at hβ_abs_lt
    set s : ℕ := Nat.floor ((x₀ - (a + (L : ℝ))) / (-β))
    have hs_le_N : s ≤ N := by
      have h1 : (s : ℝ) ≤ (x₀ - (a + (L : ℝ))) / (-β) :=
        Nat.floor_le (div_nonneg (le_of_lt hdiff_gt) (le_of_lt hneg_pos))
      have h2 : (x₀ - (a + (L : ℝ))) / (-β) ≤ 1 / (-β) :=
        div_le_div_of_nonneg_right hdiff_le (le_of_lt hneg_pos)
      have h3 : 1 / (-β) < (N : ℝ) := by
        rw [abs_of_neg hβ_neg] at hN
        have : 1 / (-β) < 2 / (-β) := div_lt_div_of_pos_right (by norm_num) hneg_pos
        exact lt_trans this hN
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_trans h1 h2) h3)
    have hlo := Nat.floor_le (div_nonneg (le_of_lt hdiff_gt) (le_of_lt hneg_pos))
    have hhi := Nat.lt_floor_add_one ((x₀ - (a + (L : ℝ))) / (-β))
    have hmul_lo : (s : ℝ) * (-β) ≤ x₀ - (a + (L : ℝ)) := (le_div_iff₀ hneg_pos).mp hlo
    have hmul_hi : x₀ - (a + (L : ℝ)) < ((s : ℝ) + 1) * (-β) := (div_lt_iff₀ hneg_pos).mp hhi
    -- Look at `x₀ + s * β - L` vs `a`: might equal `a`, so check `s` vs `s - 1`?
    -- Better: use `a + δ/2` or note `x₀ - (a + L) - s * (-β) ∈ [0, -β)`:
    -- Wait: if we pick `L = Int.floor (x₀ - a)` so `0 ≤ x₀ - (a + L) < 1`, and step DOWN by `-β`,
    -- using `s = Nat.floor ((x₀ - (a + L)) / (-β))` gives `x₀ + s * β - L ∈ [a, a + (-β))`.
    -- To get STRICT inequality `a < ...`, replace `a` by `a + (δ - (-β)) / 2`!
    -- Even simpler: let `d := (x₀ - (a + L))` with `0 < d ≤ 1`; if `s * (-β) = d`, use `s - 1`!
    by_cases heq_s : (s : ℝ) * (-β) = x₀ - (a + (L : ℝ))
    · have hs_pos : 0 < s := by
        by_contra hs0
        have hs_zero : s = 0 := by omega
        rw [hs_zero] at heq_s
        simp at heq_s
        linarith
      refine ⟨(s - 1) * q, Nat.mul_le_mul_right q (by omega), L + ((s - 1 : ℕ) : ℤ) * m₀, ?_, ?_⟩
      · have hrew : x₀ + (((s - 1) * q : ℕ) : ℝ) * α - ((L + ((s - 1 : ℕ) : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + ((s - 1 : ℕ) : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew, Nat.cast_sub hs_pos, Nat.cast_one]
        linarith
      · have hrew : x₀ + (((s - 1) * q : ℕ) : ℝ) * α - ((L + ((s - 1 : ℕ) : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + ((s - 1 : ℕ) : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew, Nat.cast_sub hs_pos, Nat.cast_one]
        linarith
    · refine ⟨s * q, Nat.mul_le_mul_right q hs_le_N, L + (s : ℤ) * m₀, ?_, ?_⟩
      · have hrew : x₀ + ((s * q : ℕ) : ℝ) * α - ((L + (s : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + (s : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew]
        have hlt_s : (s : ℝ) * (-β) < x₀ - (a + (L : ℝ)) := lt_of_le_of_ne hmul_lo heq_s
        linarith
      · have hrew : x₀ + ((s * q : ℕ) : ℝ) * α - ((L + (s : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + (s : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew]
        linarith
  · -- `β > 0`, so `0 < β < δ`: choose integer `L` so `x₀ < a + δ + L ≤ x₀ + 1`
    have hβ_lt : β < δ := by rwa [abs_of_pos hβ_pos] at hβ_abs_lt
    set L : ℤ := Int.floor (x₀ - (a + δ)) + 1
    have hdiff_gt : 0 < (a + δ + (L : ℝ)) - x₀ := by
      simp only [L, Int.cast_add, Int.cast_one]
      have := Int.lt_floor_add_one (x₀ - (a + δ))
      linarith
    have hdiff_le : (a + δ + (L : ℝ)) - x₀ ≤ 1 := by
      simp only [L, Int.cast_add, Int.cast_one]
      have := Int.floor_le (x₀ - (a + δ))
      linarith
    set s : ℕ := Nat.floor (((a + δ + (L : ℝ)) - x₀) / β)
    have hs_le_N : s ≤ N := by
      have h1 : (s : ℝ) ≤ ((a + δ + (L : ℝ)) - x₀) / β :=
        Nat.floor_le (div_nonneg (le_of_lt hdiff_gt) (le_of_lt hβ_pos))
      have h2 : ((a + δ + (L : ℝ)) - x₀) / β ≤ 1 / β :=
        div_le_div_of_nonneg_right hdiff_le (le_of_lt hβ_pos)
      have h3 : 1 / β < (N : ℝ) := by
        rw [abs_of_pos hβ_pos] at hN
        have : 1 / β < 2 / β := div_lt_div_of_pos_right (by norm_num) hβ_pos
        exact lt_trans this hN
      exact_mod_cast le_of_lt (lt_of_le_of_lt (le_trans h1 h2) h3)
    have hlo := Nat.floor_le (div_nonneg (le_of_lt hdiff_gt) (le_of_lt hβ_pos))
    have hhi := Nat.lt_floor_add_one (((a + δ + (L : ℝ)) - x₀) / β)
    have hmul_lo : (s : ℝ) * β ≤ (a + δ + (L : ℝ)) - x₀ := (le_div_iff₀ hβ_pos).mp hlo
    have hmul_hi : (a + δ + (L : ℝ)) - x₀ < ((s : ℝ) + 1) * β := (div_lt_iff₀ hβ_pos).mp hhi
    by_cases heq_s : (s : ℝ) * β = (a + δ + (L : ℝ)) - x₀
    · have hs_pos : 0 < s := by
        by_contra hs0
        have hs_zero : s = 0 := by omega
        rw [hs_zero] at heq_s
        simp at heq_s
        linarith
      refine ⟨(s - 1) * q, Nat.mul_le_mul_right q (by omega), L + ((s - 1 : ℕ) : ℤ) * m₀, ?_, ?_⟩
      · have hrew : x₀ + (((s - 1) * q : ℕ) : ℝ) * α - ((L + ((s - 1 : ℕ) : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + ((s - 1 : ℕ) : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew, Nat.cast_sub hs_pos, Nat.cast_one]
        linarith
      · have hrew : x₀ + (((s - 1) * q : ℕ) : ℝ) * α - ((L + ((s - 1 : ℕ) : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + ((s - 1 : ℕ) : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew, Nat.cast_sub hs_pos, Nat.cast_one]
        linarith
    · refine ⟨s * q, Nat.mul_le_mul_right q hs_le_N, L + (s : ℤ) * m₀, ?_, ?_⟩
      · have hrew : x₀ + ((s * q : ℕ) : ℝ) * α - ((L + (s : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + (s : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew]
        linarith
      · have hrew : x₀ + ((s * q : ℕ) : ℝ) * α - ((L + (s : ℤ) * m₀ : ℤ) : ℝ) =
            x₀ + (s : ℝ) * β - (L : ℝ) := by
          push_cast; simp only [β]; ring
        rw [hrew]
        have hlt_s : (s : ℝ) * β < (a + δ + (L : ℝ)) - x₀ := lt_of_le_of_ne hmul_lo heq_s
        linarith

/-- **Conjecture (part 2, proved):** every positive integer appears in Seelmann's sequence. -/
theorem seelmann_surjective (m : ℕ) (hm : 0 < m) : ∃ n, seelmann n = m := by
  by_contra hmiss
  push Not at hmiss
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    have hm1 : m = 1 := by omega
    exact hmiss 0 (hm1 ▸ seelmann_zero)
  -- Fact 1: the entire binary cone `⋃_k ((m - 1) 2^k, m 2^k]` is forbidden
  have hcone : ∀ n k, ¬ ((m - 1) * 2 ^ k < seelmann n ∧ seelmann n ≤ m * 2 ^ k) := by
    intro n k hband
    have heq : halfCeil^[k] (seelmann n) = m :=
      (halfCeil_iter_iff k (seelmann_pos n) hm).mpr hband
    have hmem : m ∈ seelmannRev (n + k) :=
      heq ▸ halfCeil_iter_mem (r := n) (k := k) le_rfl (seelmann_mem_seelmannRev n)
    obtain ⟨j, _, hj⟩ := mem_seelmannRev_iff.mp hmem
    exact hmiss j hj
  -- Choose slack `c = (2m - 1) / (2m - 2) ∈ (1, m / (m - 1))`
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set c : ℝ := (2 * (m : ℝ) - 1) / (2 * (m : ℝ) - 2)
  have hc_gt1 : 1 < c := by
    simp only [c]
    rw [one_lt_div (by linarith)]
    linarith
  have hmc_gt : (m : ℝ) - 1 < (m : ℝ) / c := by
    simp only [c]
    rw [lt_div_iff₀ (by positivity)]
    have hden_pos : (0 : ℝ) < 2 * (m : ℝ) - 2 := by linarith
    rw [mul_div_assoc', div_lt_iff₀ hden_pos]
    nlinarith
  -- Choose `R` via uniform irrational rotation hitting lemma
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := Real.log ((m : ℝ) - 1) / Real.log 2
  set b : ℝ := Real.log ((m : ℝ) / c) / Real.log 2
  have hδ_pos : 0 < b - a := by
    simp only [a, b, ← sub_div]
    refine div_pos ?_ hlog2_pos
    exact sub_pos.mpr (Real.log_lt_log hm1_pos hmc_gt)
  obtain ⟨R, hR⟩ := exists_rotation_hit hδ_pos
  -- Choose `M > m` large enough that `(M / (M - 1)) ^ R ≤ c`
  have htend : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ) / ((M : ℝ) - 1)) ^ R) Filter.atTop
      (nhds 1) := by
    have h1 : Filter.Tendsto (fun M : ℕ ↦ (M : ℝ) / ((M : ℝ) - 1)) Filter.atTop (nhds 1) := by
      have hrew : ∀ᶠ M : ℕ in Filter.atTop,
          (M : ℝ) / ((M : ℝ) - 1) = 1 + 1 / ((M : ℝ) - 1) := by
        filter_upwards [Filter.eventually_ge_atTop 2] with M hM
        have hM1 : (M : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          linarith
        field_simp
        ring
      refine Filter.Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
      have h0 : Filter.Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) - 1)) Filter.atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      simpa using tendsto_const_nhds.add h0
    simpa using h1.pow R
  have hev : ∀ᶠ M : ℕ in Filter.atTop, ((M : ℝ) / ((M : ℝ) - 1)) ^ R < c :=
    htend.eventually (gt_mem_nhds hc_gt1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M₀, hM₀⟩ := hev
  set M : ℕ := max (m + 1) M₀
  have hM_gt_m : m < M := by omega
  have hM2 : 2 ≤ M := by omega
  have hMR_lt_c : ((M : ℝ) / ((M : ℝ) - 1)) ^ R < c := hM₀ M (le_max_right _ _)
  -- Pick `N₀` so `seelmann n ≥ M` for all `n ≥ N₀`
  obtain ⟨N₀, hN₀⟩ := exists_eventually_ge M
  -- Apply rotation hitting lemma to `x₀ = log₂ (seelmann (tSeq N₀ 0))`
  set u₀ : ℕ := seelmann (tSeq N₀ 0)
  have hu₀_pos : (0 : ℝ) < (u₀ : ℝ) := Nat.cast_pos.mpr (seelmann_pos _)
  set x₀ : ℝ := Real.log (u₀ : ℝ) / Real.log 2
  obtain ⟨j, hjR, L, hlo_rot, hhi_rot⟩ := hR x₀ a
  have hhi_b : x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ) < b := by linarith
  -- Exponentiate `a < x₀ + j * (log 3 / log 2) - L < b` to base 2:
  have hexp_lo : ((m : ℝ) - 1) * (2 : ℝ) ^ L < (3 : ℝ) ^ j * (u₀ : ℝ) := by
    have hlog : Real.log ((m : ℝ) - 1) <
        Real.log (u₀ : ℝ) + (j : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by
      have h1 : a * Real.log 2 <
          (x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ)) * Real.log 2 :=
        mul_lt_mul_of_pos_right hlo_rot hlog2_pos
      have h2 : a * Real.log 2 = Real.log ((m : ℝ) - 1) := div_mul_cancel₀ _ (ne_of_gt hlog2_pos)
      have h3 : (x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ)) * Real.log 2 =
          Real.log (u₀ : ℝ) + (j : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by
        simp only [x₀]; field_simp
      linarith
    have hlog_lhs : Real.log (((m : ℝ) - 1) * (2 : ℝ) ^ L) =
        Real.log ((m : ℝ) - 1) + (L : ℝ) * Real.log 2 := by
      rw [Real.log_mul (ne_of_gt hm1_pos) (ne_of_gt (by positivity)), Real.log_zpow]
    have hlog_rhs : Real.log ((3 : ℝ) ^ j * (u₀ : ℝ)) =
        (j : ℝ) * Real.log 3 + Real.log (u₀ : ℝ) := by
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt hu₀_pos), Real.log_pow]
    have hlt_log : Real.log (((m : ℝ) - 1) * (2 : ℝ) ^ L) < Real.log ((3 : ℝ) ^ j * (u₀ : ℝ)) := by
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlt_log
  have hexp_hi : (3 : ℝ) ^ j * (u₀ : ℝ) < ((m : ℝ) / c) * (2 : ℝ) ^ L := by
    have hlog : Real.log (u₀ : ℝ) + (j : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 <
        Real.log ((m : ℝ) / c) := by
      have h1 : (x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ)) * Real.log 2 <
          b * Real.log 2 :=
        mul_lt_mul_of_pos_right hhi_b hlog2_pos
      have h2 : b * Real.log 2 = Real.log ((m : ℝ) / c) := div_mul_cancel₀ _ (ne_of_gt hlog2_pos)
      have h3 : (x₀ + (j : ℝ) * (Real.log 3 / Real.log 2) - (L : ℝ)) * Real.log 2 =
          Real.log (u₀ : ℝ) + (j : ℝ) * Real.log 3 - (L : ℝ) * Real.log 2 := by
        simp only [x₀]; field_simp
      linarith
    have hlog_lhs : Real.log ((3 : ℝ) ^ j * (u₀ : ℝ)) =
        (j : ℝ) * Real.log 3 + Real.log (u₀ : ℝ) := by
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt hu₀_pos), Real.log_pow]
    have hlog_rhs : Real.log (((m : ℝ) / c) * (2 : ℝ) ^ L) =
        Real.log ((m : ℝ) / c) + (L : ℝ) * Real.log 2 := by
      rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity)), Real.log_zpow]
    have hlt_log : Real.log ((3 : ℝ) ^ j * (u₀ : ℝ)) < Real.log (((m : ℝ) / c) * (2 : ℝ) ^ L) := by
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlt_log
  -- Combine with `tSeq_drift`!
  obtain ⟨H_j, hdrift_lo, hdrift_hi⟩ := tSeq_drift hM2 hN₀ j
  have hratio_ge1 : (1 : ℝ) ≤ (M : ℝ) / ((M : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hj_lt_c : ((M : ℝ) / ((M : ℝ) - 1)) ^ j < c :=
    lt_of_le_of_lt (pow_le_pow_right₀ hratio_ge1 hjR) hMR_lt_c
  have hband_lo : ((m : ℝ) - 1) * (2 : ℝ) ^ L < (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) :=
    lt_of_lt_of_le hexp_lo hdrift_lo
  have hband_hi : (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) < (m : ℝ) * (2 : ℝ) ^ L := by
    have h1 : (3 : ℝ) ^ j * (u₀ : ℝ) * ((M : ℝ) / ((M : ℝ) - 1)) ^ j <
        ((m : ℝ) / c) * (2 : ℝ) ^ L * c := by
      refine mul_lt_mul'' hexp_hi hj_lt_c (by positivity) (by positivity)
    have h2 : ((m : ℝ) / c) * (2 : ℝ) ^ L * c = (m : ℝ) * (2 : ℝ) ^ L := by
      have hc0 : c ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc_gt1)
      field_simp
    exact lt_of_le_of_lt hdrift_hi (h2 ▸ h1)
  -- Show `H_j < L`, so `K = (L - H_j).toNat` puts `seelmann (tSeq N₀ j)` in the forbidden cone!
  have hseel_gt_m : (m : ℝ) < (seelmann (tSeq N₀ j) : ℝ) := by
    have h1 : M ≤ seelmann (tSeq N₀ j) := hN₀ _ (tSeq_ge N₀ j)
    exact_mod_cast lt_of_lt_of_le hM_gt_m h1
  have hpow_lt : (2 : ℝ) ^ (H_j : ℤ) < (2 : ℝ) ^ L := by
    have h1 : (m : ℝ) * (2 : ℝ) ^ (H_j : ℤ) < (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) := by
      rw [zpow_natCast]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ H_j by positivity]
    have h2 : (m : ℝ) * (2 : ℝ) ^ (H_j : ℤ) < (m : ℝ) * (2 : ℝ) ^ L := lt_trans h1 hband_hi
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  have hHj_lt_L : (H_j : ℤ) < L := by
    by_contra hle
    push Not at hle
    have : (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (H_j : ℤ) := zpow_le_zpow_right₀ (by norm_num) hle
    linarith
  set K : ℕ := (L - (H_j : ℤ)).toNat
  have hL_eq : L = (H_j : ℤ) + (K : ℤ) := by
    have hnn : 0 ≤ L - (H_j : ℤ) := by omega
    have hK_cast : (K : ℤ) = L - (H_j : ℤ) := Int.toNat_of_nonneg hnn
    omega
  have hpow_split : (2 : ℝ) ^ L = (2 : ℝ) ^ H_j * (2 : ℝ) ^ K := by
    rw [hL_eq, zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [hpow_split] at hband_lo hband_hi
  have h2Hj_pos : (0 : ℝ) < (2 : ℝ) ^ H_j := by positivity
  have hfinal_lo : ((m : ℝ) - 1) * (2 : ℝ) ^ K < (seelmann (tSeq N₀ j) : ℝ) := by
    have : (2 : ℝ) ^ H_j * (((m : ℝ) - 1) * (2 : ℝ) ^ K) <
        (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left this (le_of_lt h2Hj_pos)
  have hfinal_hi : (seelmann (tSeq N₀ j) : ℝ) < (m : ℝ) * (2 : ℝ) ^ K := by
    have : (2 : ℝ) ^ H_j * (seelmann (tSeq N₀ j) : ℝ) <
        (2 : ℝ) ^ H_j * ((m : ℝ) * (2 : ℝ) ^ K) := by linarith
    exact lt_of_mul_lt_mul_left this (le_of_lt h2Hj_pos)
  have hnat_lo : (m - 1) * 2 ^ K < seelmann (tSeq N₀ j) := by
    have hcast : (((m - 1) * 2 ^ K : ℕ) : ℝ) < (seelmann (tSeq N₀ j) : ℝ) := by
      push_cast
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      exact hfinal_lo
    exact_mod_cast hcast
  have hnat_hi : seelmann (tSeq N₀ j) ≤ m * 2 ^ K := by
    have hcast : (seelmann (tSeq N₀ j) : ℝ) < ((m * 2 ^ K : ℕ) : ℝ) := by
      push_cast; exact hfinal_hi
    exact le_of_lt (by exact_mod_cast hcast)
  exact hcone (tSeq N₀ j) K ⟨hnat_lo, hnat_hi⟩

end LeanLab.A268642
