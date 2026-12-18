import Mathlib

/-!
# OEIS A088643: greedy prime-sum rows are permutations

Row `n ≥ 1` is built greedily: start with `n`; the next term is always the largest `m` with
`1 ≤ m < n` that has not yet appeared in the row and such that `m` plus the previous term is
prime. Stop when no such `m` exists. For example, row 8 is `8, 5, 6, 7, 4, 3, 2, 1`.

**Conjecture:** row `n` is always a permutation of `{1, …, n}`.
It has been verified for `n ≤ 400000`.

## References
* [OEIS A088643](https://oeis.org/A088643)
-/

namespace LeanLab.A088643

/-- The next term of row `n` after `prev`, given the terms `used` so far: the largest unused
`m` with `1 ≤ m < n` such that `m + prev` is prime, if there is one. -/
def nextTerm (n prev : ℕ) (used : List ℕ) : Option ℕ :=
  ((List.range n).reverse.filter fun m ↦
    1 ≤ m && !used.contains m && decide (m + prev).Prime).head?

/-- Extend a row (stored in reverse in `acc`) for at most `fuel` more steps. -/
def rowAux (n : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc.reverse
  | fuel + 1, prev, acc =>
    match nextTerm n prev acc with
    | none => acc.reverse
    | some m => rowAux n fuel m (m :: acc)

/-- Row `n` of A088643. A row has at most `n` terms, so `n` steps of fuel are enough. -/
def row (n : ℕ) : List ℕ :=
  rowAux n n n [n]

/-! ### Sanity checks against the OEIS data -/

#guard (List.range' 1 9).flatMap row ==
  [1, 2, 1, 3, 2, 1, 4, 3, 2, 1, 5, 2, 3, 4, 1, 6, 5, 2, 3, 4, 1, 7, 6, 5, 2, 3, 4, 1,
    8, 5, 6, 7, 4, 3, 2, 1, 9, 8, 5, 6, 7, 4, 3, 2, 1]

/-- The conjecture holds for `1 ≤ n ≤ 150`. -/
#guard (List.range' 1 150).all fun n ↦
  (row n).length == n && (row n).all (fun m ↦ 1 ≤ m && m ≤ n) && decide (row n).Nodup

/-! ### The conjecture (open) -/

/-- **Conjecture:** row `n` of A088643 is a permutation of `{1, …, n}`. -/
theorem row_perm (n : ℕ) (hn : 1 ≤ n) : (row n).Perm (List.range' 1 n) := by
  sorry

end LeanLab.A088643
