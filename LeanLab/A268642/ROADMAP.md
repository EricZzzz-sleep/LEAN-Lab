# Proof Roadmap: Seelmann's Sequence Is a Permutation (OEIS A268642)

**Status:** Placeholder (not started yet)

**Target theorems** ([`Seelmann.lean`](Seelmann.lean)):

```lean
theorem seelmann_pos (n : ℕ) : 0 < seelmann n
theorem seelmann_injective : Function.Injective seelmann
theorem seelmann_surjective (m : ℕ) (hm : 0 < m) : ∃ n, seelmann n = m
```

**Conjecture:** Starting with $a(1) = 1$ and setting $a(n + 1) = \lceil a(n)/2 \rceil$ if unused
and $3a(n)$ otherwise, every positive integer appears exactly once.

---

## Planned Sections (TBD)

* **Core obstructions & literature:** *To be drafted when work on A268642 begins (including checking
  the claimed proof mentioned on OEIS).*
* **Attack tracks:** *To be drafted.*
* **Lean 4 milestones:** *To be drafted.*

---

## Progress Log

> Every update to this problem should update the relevant milestone status above and append a dated
> annotation below.

* **2026-12-17:** Created placeholder roadmap alongside the stated warm-up (`seelmann_pos`) and
  conjecture (`seelmann_injective`, `seelmann_surjective`) in [`Seelmann.lean`](Seelmann.lean).
