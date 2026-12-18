# Proof Roadmap: Sums of `1 / (p - 1)` Over Consecutive Primes Are Distinct (OEIS A006093)

**Status:** Placeholder (not started yet)

**Target theorem** ([`PrimeReciprocalSums.lean`](PrimeReciprocalSums.lean)):

```lean
theorem recipSum_eq_iff {i j s t : ℕ} (hij : i ≤ j) (hst : s ≤ t)
    (h : recipSum i j = recipSum s t) : i = s ∧ j = t
```

**Conjecture** (Zhi-Wei Sun): All sums $\sum_{k=s}^{t} \frac{1}{p_k - 1}$ ($s \le t$) over runs
of consecutive primes are pairwise distinct.

---

## Planned Sections (TBD)

* **Core obstructions & literature:** *To be drafted when work on A006093 begins.*
* **Attack tracks:** *To be drafted.*
* **Lean 4 milestones:** *To be drafted.*

---

## Progress Log

> Every update to this problem should update the relevant milestone status above and append a dated
> annotation below.

* **2026-12-17:** Created placeholder roadmap alongside the stated conjecture (`recipSum_eq_iff`)
  in [`PrimeReciprocalSums.lean`](PrimeReciprocalSums.lean).
