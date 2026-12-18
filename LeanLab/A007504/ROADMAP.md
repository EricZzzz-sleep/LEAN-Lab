# Proof Roadmap: Representations by Sums of the First `n` Primes (OEIS A007504)

**Status:** Placeholder (not started yet)

**Target theorem** ([`SumsOfPrimeSums.lean`](SumsOfPrimeSums.lean)):

```lean
theorem sun_conjecture (n : ℕ) (hn : 5340 ≤ n) :
    ∃ i j k, 0 < i ∧ 0 < j ∧ 0 < k ∧ n = primeSum i + primeSum j + 2 * primeSum k
```

**Conjecture** (Zhi-Wei Sun): Every integer $n \ge 5340$ can be written as $S(i) + S(j) + 2S(k)$
with $i, j, k > 0$, where $S(m)$ is the sum of the first $m$ primes.

---

## Planned Sections (TBD)

* **Core obstructions & literature:** *To be drafted when work on A007504 begins.*
* **Attack tracks:** *To be drafted.*
* **Lean 4 milestones:** *To be drafted.*

---

## Progress Log

> Every update to this problem should update the relevant milestone status above and append a dated
> annotation below.

* **2026-12-17:** Created placeholder roadmap alongside the stated conjecture (`sun_conjecture`) in
  [`SumsOfPrimeSums.lean`](SumsOfPrimeSums.lean).
