import LeanLab.A088643.PrimeSumRows

/-!
# OEIS A088643: the block reduction

Every row computed so far splits as `B ++ row (k - 1)`, where the first block `B` is a
permutation of the interval `{k, …, n}`: once the greedy process has used exactly `{k, …, n}`
and its last term plus `k - 1` is prime, it continues with `k - 1` and from then on behaves
exactly like row `k - 1`.

This file proves that reduction. If every row `m ≤ n` has such a closed first block
(`Closes m`), then row `n` is a permutation of `{1, …, n}` (`row_perm_of_closes`). Whether every
row closes is the open core of the conjecture. Closing is certified by a finite prefix of the row
(`ClosesAt n L k`, decidable), which is much shorter than the row itself.

## Main results

* `row_eq`: row `n` is `n` followed by the fuel-free greedy process `greedy n (desc n)`.
* `row_eq_append`: if row `n` closes after `L` steps at `k ≥ 2`, then
  `row n = (first L + 1 terms) ++ row (k - 1)`.
* `row_perm_of_closes`: if every row `m` with `1 ≤ m ≤ n` closes, then row `n` is a permutation
  of `{1, …, n}`.
-/

namespace LeanLab.A088643

/-! ### A fuel-free model of the greedy process

The greedy step only looks at the *available* numbers (unused, in `[1, n)`), listed from
largest to smallest. We model it directly on that list. -/

/-- The available numbers of row `n` once the terms in `used` have appeared, largest first. -/
def avail (n : ℕ) (used : List ℕ) : List ℕ :=
  (List.range n).reverse.filter fun m ↦ 1 ≤ m && !used.contains m

/-- The numbers `k - 1, k - 2, …, 1`. -/
def desc (k : ℕ) : List ℕ :=
  (List.range k).reverse.filter fun m ↦ 1 ≤ m

/-- The greedy selection predicate: `m` may follow `p` when `m + p` is prime. -/
abbrev ok (p m : ℕ) : Bool := decide (m + p).Prime

/-- Remove `m` from the list of available numbers. -/
def remove (m : ℕ) (A : List ℕ) : List ℕ := A.filter (· != m)

theorem length_remove_lt {A : List ℕ} {m : ℕ} (h : m ∈ A) : (remove m A).length < A.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨m, h, by simp⟩

/-- The rest of the greedy row from the last term `p`, with available numbers `A`. -/
def greedy (p : ℕ) (A : List ℕ) : List ℕ :=
  match _h : A.find? (ok p) with
  | none => []
  | some m => m :: greedy m (remove m A)
termination_by A.length
decreasing_by exact length_remove_lt (List.mem_of_find?_eq_some _h)

theorem greedy_eq (p : ℕ) (A : List ℕ) :
    greedy p A = match A.find? (ok p) with
      | none => []
      | some m => m :: greedy m (remove m A) := by
  rw [greedy.eq_def]
  split
  next heq => rw [heq]
  next m heq => rw [heq]

theorem greedy_of_none {p : ℕ} {A : List ℕ} (h : A.find? (ok p) = none) : greedy p A = [] := by
  rw [greedy_eq, h]

theorem greedy_of_some {p m : ℕ} {A : List ℕ} (h : A.find? (ok p) = some m) :
    greedy p A = m :: greedy m (remove m A) := by
  rw [greedy_eq, h]

theorem nextTerm_eq (n prev : ℕ) (used : List ℕ) :
    nextTerm n prev used = (avail n used).find? (ok prev) := by
  rw [nextTerm, avail, ← List.head?_filter, List.filter_filter]
  congr 2
  funext m
  simp [Bool.and_comm]

theorem avail_cons (n m : ℕ) (used : List ℕ) :
    avail n (m :: used) = remove m (avail n used) := by
  simp only [avail, remove, List.filter_filter]
  congr 1
  funext x
  simp only [List.contains_cons]
  cases hx : x == m <;> simp_all [Bool.and_comm]

theorem length_avail_le (n : ℕ) (used : List ℕ) : (avail n used).length ≤ n := by
  rw [avail]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- `rowAux` agrees with the fuel-free model as long as the fuel lasts. -/
theorem rowAux_eq (n : ℕ) :
    ∀ (fuel p : ℕ) (acc : List ℕ), (avail n acc).length ≤ fuel →
      rowAux n fuel p acc = acc.reverse ++ greedy p (avail n acc)
  | 0, p, acc, h => by
    have : avail n acc = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [rowAux, this, greedy_of_none (by simp)]
    simp
  | fuel + 1, p, acc, h => by
    rw [rowAux, nextTerm_eq]
    cases hm : (avail n acc).find? (ok p) with
    | none => simp [greedy_of_none hm]
    | some m =>
      have hmem := List.mem_of_find?_eq_some hm
      have hlen : (avail n (m :: acc)).length ≤ fuel := by
        rw [avail_cons]
        have := length_remove_lt hmem
        omega
      simp only
      rw [rowAux_eq n fuel m (m :: acc) hlen, greedy_of_some hm, avail_cons]
      simp

theorem avail_singleton (n : ℕ) : avail n [n] = desc n := by
  rw [avail, desc]
  apply List.filter_congr
  intro x hx
  have : x < n := by simpa using hx
  simp only [List.contains_cons, List.contains_nil, Bool.or_false]
  have : (x == n) = false := by simp; omega
  simp [this]

/-- Row `n` is `n` followed by the greedy continuation on `n - 1, …, 1`. -/
theorem row_eq (n : ℕ) : row n = n :: greedy n (desc n) := by
  rw [row, rowAux_eq n n n [n] (length_avail_le n [n]), avail_singleton]
  rfl

/-! ### Running the greedy process for a bounded number of steps -/

/-- Run at most `L` greedy steps from last term `p` with available numbers `A`; return the terms
produced, the last term, and the numbers still available. -/
def run : ℕ → ℕ → List ℕ → List ℕ × ℕ × List ℕ
  | 0, p, A => ([], p, A)
  | L + 1, p, A =>
    match A.find? (ok p) with
    | none => ([], p, A)
    | some m =>
      let r := run L m (remove m A)
      (m :: r.1, r.2.1, r.2.2)

theorem greedy_run (L : ℕ) :
    ∀ (p : ℕ) (A : List ℕ),
      greedy p A = (run L p A).1 ++ greedy (run L p A).2.1 (run L p A).2.2 := by
  induction L with
  | zero => intro p A; simp [run]
  | succ L ih =>
    intro p A
    cases hm : A.find? (ok p) with
    | none => simp [run, hm, greedy_of_none hm]
    | some m =>
      simp only [run, hm]
      rw [greedy_of_some hm, ih m]
      simp

theorem nodup_filter {A : List ℕ} (h : A.Nodup) (q : ℕ → Bool) : (A.filter q).Nodup :=
  h.sublist List.filter_sublist

theorem run_perm (L : ℕ) :
    ∀ (p : ℕ) (A : List ℕ), A.Nodup → ((run L p A).1 ++ (run L p A).2.2).Perm A := by
  induction L with
  | zero => intro p A _; simp [run]
  | succ L ih =>
    intro p A hA
    cases hm : A.find? (ok p) with
    | none => simp [run, hm]
    | some m =>
      simp only [run, hm]
      have hmem := List.mem_of_find?_eq_some hm
      have h1 := ih m (remove m A) (nodup_filter hA _)
      refine (h1.cons m).trans ?_
      rw [remove, ← hA.erase_eq_filter]
      exact (List.perm_cons_erase hmem).symm

theorem nodup_desc (k : ℕ) : (desc k).Nodup :=
  nodup_filter ((List.reverse_perm _).nodup_iff.2 List.nodup_range) _

theorem mem_desc {k x : ℕ} : x ∈ desc k ↔ 1 ≤ x ∧ x < k := by
  simp [desc, And.comm]

theorem desc_one : desc 1 = [] := by decide

theorem desc_succ {k : ℕ} (hk : 1 ≤ k) : desc (k + 1) = k :: desc k := by
  rw [desc, desc, List.range_succ, List.reverse_append]
  simp [hk]

theorem cons_desc_perm {n : ℕ} (hn : 1 ≤ n) : (n :: desc n).Perm (List.range' 1 n) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro x
    simp only [List.mem_cons, mem_desc, List.mem_range'_1]
    omega
  · refine List.nodup_cons.2 ⟨fun h ↦ ?_, nodup_desc n⟩
    have := (mem_desc.1 h).2
    omega
  · exact List.nodup_range'

/-! ### The block reduction -/

/-- Row `n` **closes after `L` steps at `k`**: after the first `L` greedy steps the available
numbers are exactly `k - 1, …, 1`, and either nothing is left (`k = 1`) or the last term plus
`k - 1` is prime. In the second case the terms so far form a permutation of `{k, …, n}`, the next
term is `k - 1`, and the rest of the row is exactly row `k - 1`. -/
def ClosesAt (n L k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ n ∧ (run L n (desc n)).2.2 = desc k ∧
    (k = 1 ∨ ((run L n (desc n)).2.1 + (k - 1)).Prime)

instance (n L k : ℕ) : Decidable (ClosesAt n L k) := by
  unfold ClosesAt; infer_instance

/-- Row `n` has a closed first block. -/
def Closes (n : ℕ) : Prop := ∃ L k, ClosesAt n L k

/-- **Block decomposition.** If row `n` closes after `L` steps at `k ≥ 2`, then row `n` is its
first `L + 1` terms followed by row `k - 1`. -/
theorem row_eq_append {n L k : ℕ} (h : ClosesAt n L k) (hk : 2 ≤ k) :
    row n = (n :: (run L n (desc n)).1) ++ row (k - 1) := by
  obtain ⟨-, -, hA, hp⟩ := h
  have hp : ((run L n (desc n)).2.1 + (k - 1)).Prime := hp.resolve_left (by omega)
  have hdk : desc k = (k - 1) :: desc (k - 1) := by
    have := desc_succ (k := k - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hfind : (desc k).find? (ok (run L n (desc n)).2.1) = some (k - 1) := by
    rw [hdk]
    exact List.find?_cons_of_pos (by simpa [ok, Nat.add_comm] using hp)
  have hfilter : remove (k - 1) (desc k) = desc (k - 1) := by
    rw [hdk, remove, List.filter_cons_of_neg (by simp), List.filter_eq_self]
    intro a ha
    have := (mem_desc.1 ha).2
    simp; omega
  rw [row_eq n, greedy_run L, hA, greedy_of_some hfind, hfilter, row_eq (k - 1)]
  simp

/-- **Reduction theorem.** If every row `m` with `1 ≤ m ≤ n` has a closed first block, then
row `n` is a permutation of `{1, …, n}`. -/
theorem row_perm_of_closes {n : ℕ} (hn : 1 ≤ n) (h : ∀ m, 1 ≤ m → m ≤ n → Closes m) :
    (row n).Perm (List.range' 1 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨L, k, hc⟩ := h n hn (Nat.le_refl n)
    have hperm := run_perm L n (desc n) (nodup_desc n)
    rw [hc.2.2.1] at hperm
    -- `n :: (terms so far) ++ desc k` is a permutation of `{1, …, n}`.
    have hall : ((n :: (run L n (desc n)).1) ++ desc k).Perm (List.range' 1 n) :=
      ((hperm.cons n).trans (cons_desc_perm hn) :)
    by_cases hk : k = 1
    · subst hk
      rw [desc_one, List.append_nil] at hall
      rw [row_eq n, greedy_run L, hc.2.2.1, desc_one, greedy_of_none (by simp)]
      simpa using hall
    · have hk2 : 2 ≤ k := by have := hc.1; omega
      have hsub : (row (k - 1)).Perm (desc k) := by
        have ih' := ih (k - 1) (by have := hc.2.1; omega) (by omega)
          (fun m hm hmk ↦ h m hm (by have := hc.2.1; omega))
        have hd := cons_desc_perm (n := k - 1) (by omega)
        have hdk : desc k = (k - 1) :: desc (k - 1) := by
          have := desc_succ (k := k - 1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at this
        rw [hdk]
        exact ih'.trans hd.symm
      rw [row_eq_append hc hk2]
      exact (hsub.append_left _).trans hall

/-! ### Sanity checks: the first blocks of rows 20 and 50 -/

-- Row 20 = `20, 17, 14, 15, 16, 13, 18, 19, 12` (a permutation of `{12, …, 20}`) ++ row 11.
#guard decide (ClosesAt 20 8 12)
-- Row 50 starts with a permutation of `{33, …, 50}`, followed by row 32.
#guard decide (ClosesAt 50 17 33)
#guard row 50 = (50 :: (run 17 50 (desc 50)).1) ++ row 32

end LeanLab.A088643
