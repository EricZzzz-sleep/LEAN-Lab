# Proof Roadmap: Greedy Prime-Sum Rows Are Permutations (OEIS A088643)

**Status:** Placeholder (not started yet)

**Target theorem** ([`PrimeSumRows.lean`](PrimeSumRows.lean)):

```lean
theorem row_perm (n : ℕ) (hn : 1 ≤ n) : (row n).Perm (List.range' 1 n)
```

**Conjecture:** For every $n \ge 1$, building row $n$ greedily from $n$ by repeatedly choosing the
largest unused $m \in \{1, \dots, n - 1\}$ such that $m + \text{prev}$ is prime always produces a
permutation of $\{1, \dots, n\}$.

---

## Planned Sections (TBD)

* **Core obstructions & literature:** *To be drafted when work on A088643 begins.*
* **Attack tracks:** *To be drafted.*
* **Lean 4 milestones:** *To be drafted.*

---

## Progress Log

> Every update to this problem should update the relevant milestone status above and append a dated
> annotation below.

* **2026-12-17:** Created placeholder roadmap alongside the stated conjecture (`row_perm`) and
  `#guard` verification up to `n = 150` in [`PrimeSumRows.lean`](PrimeSumRows.lean).
