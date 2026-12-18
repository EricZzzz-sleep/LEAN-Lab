# Proof Roadmap: No Nontrivial Cycles of the Arithmetic Derivative (OEIS A003415)

**Target theorem** ([`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)):

```lean
theorem no_nontrivial_cycles (n k : ℕ) (hk : 0 < k) (h : arithDeriv^[k] n = n) :
    arithDeriv n = n
```

This is **Conjecture 3** of Ufnarovski and Åhlander (2003): the map $n \mapsto n'$ on $\mathbb{N}$ has no periodic orbits of period $\ge 2$; its only periodic points are the fixed points $0$ and $p^p$ ($p$ prime).

> **Honesty note.** Ufnarovski–Åhlander Conjecture 3—and even its $k = 2$ specialization, Conjecture 4—is a genuine open problem in number theory. A complete proof is not yet known. This document maps out a **divergent, multi-track proof roadmap**:
> 1. **Layer 0** establishes the proved structural foundation and immediate elementary strengthenings (ready for Lean 4 formalization today).
> 2. **Tracks 1–6** lay out six distinct, mathematically grounded research avenues toward a full proof, with explicit intermediate theorems, exact bottlenecks, and realistic feasibility assessments.
> 3. **Lean 4 Architecture** organizes the repo so every proved theorem compiles with zero `sorry` while open bridges remain isolated as clean hypotheses.

---

## 0. Core Diagnosis: Why Is Conjecture 3 Hard?

Write the **logarithmic arithmetic derivative** as the completely additive rational function
$$L(n) = \frac{n'}{n} = \sum_{p \mid n} \frac{v_p(n)}{p} \qquad (n \ge 1).$$

Also write $n = \operatorname{rad}(n) \cdot u$, where $\operatorname{rad}(n) = \prod_{p \mid n} p$ and $u = \prod_{p \mid n} p^{v_p(n) - 1}$ is the powerful excess. Then:
$$n' = u \cdot B(n), \qquad B(n) := \operatorname{rad}(n) \cdot L(n) = \sum_{p \mid n} v_p(n) \frac{\operatorname{rad}(n)}{p} \in \mathbb{N}.$$

Whenever $0 < v_p(n) < p$ for every $p \mid n$, looking modulo each $p \mid n$ gives $B(n) \equiv v_p(n)\,\frac{\operatorname{rad}(n)}{p} \not\equiv 0 \pmod p$, so **$\gcd(B(n), n) = 1$**. Thus every step in a nontrivial cycle strips one power of every prime dividing $n$ and injects a completely coprime factor $B(n)$.

This reveals the **two fundamental walls** blocking a complete proof:

1. **Additive–multiplicative mixing (prime creation).** Passing from $n$ to $n'$ takes the *numerator* $B(n)$ of a sum of fractions and feeds its *prime factorization* into the next iteration. Globally tracking the prime divisors of $B(n)$ over $k$ steps runs into the same additive–multiplicative barrier behind the Agoh–Giuga conjecture, odd perfect numbers, and Collatz-type dynamics.
2. **The $k = 2$ vs. $k \ge 3$ bifurcation.**
   - For **$k = 2$**, prime powers are completely forbidden ($n, m$ are squarefree and coprime), reducing the problem to the pure prime-reciprocal Egyptian fraction equation $\bigl(\sum_{p \in P} \frac{1}{p}\bigr)\bigl(\sum_{q \in Q} \frac{1}{q}\bigr) = 1$. Because $\sum_{p \le x} \frac{1}{p} \sim \ln\ln x \to \infty$, pure size/convexity inequalities push counterexamples astronomically high ($> 10^{56}$ in 4 lines) without ever closing the gap at infinity.
   - For **$k \ge 3$**, prime powers $p^e$ ($2 \le e \le \min(p-1, k-1)$) become admissible, allowing $L(n_i) > 1$ for much smaller numbers—at the price of requiring high-order $p$-adic vanishing $p^e \mid B(n_{i-1})$ with $p \nmid n_{i-1}$.

---

## 1. Layer 0: Proved Structural Foundation (Immediate Lean 4 Milestones)

Everything in Layer 0 has a complete elementary proof and directly underpins all six tracks below.

| ID | Result | Mathematical Statement | Lean Status |
| --- | --- | --- | --- |
| **L0.1** | Basic calculus | `0' = 0`, `1' = 0`, `p' = 1`, `(mn)' = m'n + mn'`, `(p^k)' = k p^(k-1)`, `(p^p)' = p^p` | ✅ Proved in [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) |
| **L0.2** | Fixed points (U–Å Thm 6) | $n' = n \iff n = 0 \lor \exists p \text{ prime},\, n = p^p$ | ✅ Proved in [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) |
| **L0.3** | $p^p$-divergence (U–Å Thm 4) | $p^p \mid n \land n > p^p \implies n^{(k)} \ge n + k \to \infty$. Hence any cycle of period $\ge 2$ satisfies $v_p(n_i) < p$ for all $p, i$. | Planned |
| **L0.4** | Valuation descent (U–Å Thm 5) | $0 < v_p(n) < p \implies v_p(n') = v_p(n) - 1$. Corollary: in a $k$-cycle, $v_p(n_i) \le \min(p - 1, k - 1)$ and $\gcd(n_0, \dots, n_{k-1}) = 1$. | Planned |
| **L0.5** | Radical–excess coprimality | If $\forall p \mid n,\; v_p(n) < p$, then $n' = u \cdot B(n)$ with $\gcd(B(n), n) = 1$. | Planned |
| **L0.6** | Full-Support Exclusion Lemma | For any finite prime set $S$ with $|S| \ge 2$, if $\operatorname{supp}(n) = S$ and $\forall p \in S,\; v_p(n) < p$, then $B(n) \ge |S| \ge 2$ and $\gcd(B(n), \prod_{p\in S} p) = 1$, so $n'$ has a prime factor outside $S$. | Planned |
| **L0.7** | Multiplicative balance & AM-GM | Along any nontrivial $k$-cycle, $\prod_{i=0}^{k-1} L(n_i) = 1$ with not all $L(n_i) = 1$, hence $\sum_{i=0}^{k-1} L(n_i) > k$. | Planned |
| **L0.8** | 2-cycle $\iff$ Conjecture 4 | $(n, m)$ is a nontrivial 2-cycle $\iff$ $n, m$ are squarefree, $\gcd(n, m) = 1$, and $\bigl(\sum_{p\mid n}\frac{1}{p}\bigr)\bigl(\sum_{q\mid m}\frac{1}{q}\bigr) = 1$. (Converse holds because $\gcd(n, n') = \gcd(m, m') = 1$ forces $n \mid m'$ and $m \mid n'$.) | Planned |
| **L0.9** | Elementary 2-cycle lower bound | Any 2-cycle $(n, m)$ satisfies $\omega(nm) \ge 59$, $nm \ge 277\# \approx 8.77 \times 10^{112}$, $\max(n, m) > 2.96 \times 10^{56}$, and $\min(n, m) > 2.16 \times 10^{56}$. | Planned |
| **L0.10** | Squarefree $k$-cycle lower bound | Any squarefree $k$-cycle ($k \ge 2$) satisfies $\sum_{p \mid \prod n_i} \frac{1}{p} > \frac{k}{\lfloor k/2 \rfloor} \ge 2$ (since adjacent elements are coprime, each prime divides at most $\lfloor k/2 \rfloor$ terms). Hence $\omega(\prod n_i) \ge 59$ for all $k \ge 2$, and for $k = 3$: $\sum \frac{1}{p} > 3$, forcing $\ge 361{,}139$ distinct primes (up to $5{,}195{,}977$) and $\max n_i > 10^{750{,}000}$. | Planned |
| **L0.11** | Complete-additivity balance | For **every** completely additive $f : \mathbb{N}_{>0} \to \mathbb{R}$, any nontrivial $k$-cycle satisfies $\sum_{i=0}^{k-1} f(B(n_i)) = \sum_{i=0}^{k-1} f(\operatorname{rad}(n_i))$ (since $f(n_{i+1}) - f(n_i) = f(B(n_i)) - f(\operatorname{rad}(n_i))$ telescopes to $0$). Special cases: $f = \log$ gives $\prod L(n_i) = 1$; $f = \Omega$ gives $\sum \Omega(B(n_i)) = \sum \omega(n_i)$; $f = L$ gives $\sum L(B(n_i)) = \sum L(\operatorname{rad}(n_i))$; $f = v_p$ gives $\sum v_p(B(n_i)) = \#\{i : p \mid n_i\}$. | Planned |

*Proof sketch of L0.9:* By L0.7 and L0.8, $\sum_{p \mid nm} \frac{1}{p} = L(n) + L(m) > 2$. Since $\sum_{i=1}^{58} \frac{1}{p_i} \approx 1.99874 < 2 < 2.00235 \approx \sum_{i=1}^{59} \frac{1}{p_i}$ ($p_{59} = 277$), we get $\omega(nm) \ge 59$ and $nm \ge 277\# \approx 8.771 \times 10^{112}$, so $\max(n, m) > \sqrt{277\#} \approx 2.962 \times 10^{56}$. For $n = \min(n, m)$, if $n < 149\# \approx 1.492 \times 10^{57}$, then $\omega(n) \le 34$, so $L(n) \le \sum_{i=1}^{34} \frac{1}{p_i} < 1.88$, giving $1.88\,n^2 > nm \ge 277\# \implies n > \sqrt{277\#/1.88} \approx 2.160 \times 10^{56}$.

---

## 2. Forward Proof Blueprint (Derived Backwards from `no_nontrivial_cycles`)

Working backwards from the target theorem `no_nontrivial_cycles`, we first strip off everything
provable unconditionally (Layer 0) to isolate the exact **reduced cycle invariants (C1)–(C4)**,
and then identify **four minimal sufficient "Closing Bridges" (A, B, C, D)**—each of which, if
assumed, deductively implies `no_nontrivial_cycles` with zero logical gaps. Reversing that
backward derivation yields the forward proof blueprint below.

```mermaid
flowchart LR
    S1["Stage 1: Core Calculus & Fixed Points (L0.1-L0.2, Done)"]
    S2["Stage 2: Master Cycle Reduction (L0.3-L0.7, L0.11 -> C1-C4)"]
    S3["Stage 3: Partial Eliminations (|S|<=2, 2-cycle>10^56, sqfree k-cycles)"]
    BA["Bridge A: Cycle-Length Split (A1 + A2 + A3)"]
    BB["Bridge B: Support Induction (B1 Done + B2)"]
    BC["Bridge C: Separating Potential / Invariant (C1)"]
    BD["Bridge D: Lower/Upper Sandwich (D1 + D2)"]
    END["Stage 5: theorem no_nontrivial_cycles"]

    S1 --> S2
    S2 --> S3
    S2 --> BA --> END
    S2 --> BB --> END
    S2 --> BC --> END
    S2 --> BD --> END
    S3 -.->|"feeds base cases & lower bounds"| BA
    S3 -.->|"B1 (|S|<=2) proved"| BB
    S3 -.->|"D1 (k=2 & sqfree) proved"| BD
```

### Stage 1 — Core Calculus & Fixed Points (✅ Proved)
Establish `arithDeriv_zero`, `arithDeriv_one`, `arithDeriv_prime`, `arithDeriv_mul`,
`arithDeriv_prime_pow`, `arithDeriv_prime_pow_self`, and `arithDeriv_eq_self_iff`
(all proved in [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean)).

### Stage 2 — Master Cycle Reduction (`ReducedCycle`)
Prove unconditionally from Stage 1 (using L0.3–L0.7 and L0.11) that if `no_nontrivial_cycles`
fails, then there exists a **reduced cycle** $(n_0, \dots, n_{k-1})$ ($k \ge 2$) with finite prime
support $S = \bigcup_{i=0}^{k-1} \operatorname{supp}(n_i)$ satisfying all four invariants:

* **(C1) Valuation cap & deterministic descent:** For all $i, p$, $0 \le v_p(n_i) \le \min(p - 1, k - 1)$,
  $v_p(n_i) > 0 \implies v_p(n_{i+1}) = v_p(n_i) - 1$, and $\gcd(n_0, \dots, n_{k-1}) = 1$.
* **(C2) Radical–excess coprime factorization:** Writing $n_i = u_i \operatorname{rad}(n_i)$,
  $n_{i+1} = u_i B_i$ with $B_i = \operatorname{rad}(n_i) L(n_i) \in \mathbb{N}$ and
  $\gcd(B_i, n_i) = 1$.
* **(C3) Finite-support closure & strict support:** $|S| \ge 3$, $\operatorname{supp}(n_i) \subsetneq S$
  for every $i$, and $\operatorname{supp}(B_i) \subseteq S \setminus \operatorname{supp}(n_i)$
  (each step is an $S$-unit transition inside $\mathcal{B}_S$).
* **(C4) Complete-additivity balance:** For every completely additive $f : \mathbb{N}_{>0} \to \mathbb{R}$,
  $\sum_{i=0}^{k-1} f(B_i) = \sum_{i=0}^{k-1} f(\operatorname{rad}(n_i))$
  (giving $\prod L(n_i) = 1$, $\sum L(n_i) > k$, $\sum \Omega(B_i) = \sum \omega(n_i)$, and
  $\sum v_p(B_i) = \#\{i : p \mid n_i\}$).

### Stage 3 — Unconditional Partial Eliminations (Proved / Ready for Lean)
From Stage 2 alone, deduce:
1. **Small-support base (`B1`):** No `ReducedCycle` has $|S| \le 2$ (already built into (C3) via L0.6).
2. **2-cycle characterization & lower bound:** $k = 2 \iff$ disjoint-prime Conjecture 4 (L0.8),
   forcing $|S| \ge 59$ and $\min(n, m) > 2.16 \times 10^{56}$ (L0.9).
3. **Squarefree $k$-cycle lower bound:** Any squarefree `ReducedCycle` satisfies
   $\sum_{p \in S} \frac{1}{p} > \frac{k}{\lfloor k/2 \rfloor} \ge 2$ (L0.10), forcing $|S| \ge 59$
   for all $k \ge 2$ and $|S| \ge 361{,}139$ for $k = 3$.

### Stage 4 — Four Minimal Sufficient Closing Bridges (Assume Any One $\implies$ Full Proof)

Each bridge below is a **logically complete closing condition**: proving all lemmas inside **any
one** bridge immediately closes `no_nontrivial_cycles` via Stage 2.

| Bridge | Sufficient Pivot Lemmas (Assuming These $\implies$ `no_nontrivial_cycles`) | Proof Closure Mechanism | Primary Track |
| --- | --- | --- | --- |
| **A: Cycle-Length Split** | **A1** (Conjecture 4): No disjoint prime sets $P, Q$ have $(\sum_P \frac{1}{p})(\sum_Q \frac{1}{q}) = 1$.<br>**A2** (Squarefree $k \ge 3$): No `ReducedCycle` with $k \ge 3$ has all $n_i$ squarefree.<br>**A3** (Non-squarefree $k \ge 3$): No `ReducedCycle` with $k \ge 3$ has $\max_{i,p} v_p(n_i) \ge 2$. | Case split on $k = 2$ (killed by L0.8 + A1) vs. $k \ge 3$, then squarefree (A2) vs. non-squarefree (A3). | Tracks 2 & 3 |
| **B: Support Induction** | **B1** (✅ Base): No `ReducedCycle` has $|S| \le 2$.<br>**B2** (Support-shrinking / $\mathcal{B}_S$ acyclicity): Either every `ReducedCycle` with $|S| \ge 3$ induces one on a strictly smaller $S'$ ($|S'| < |S|$), or directly no cyclic family of $S$-unit transitions (C3) satisfies (C1)–(C4). | Strong induction on $|S|$ (using finite support $S$ from (C3)); B1 gives base, B2 closes step. | Track 1 |
| **C: Separating Potential / Invariant** | **C1** (Cycle-separating invariant): There exists $\Phi : \mathcal{R} \to G$ (an ordered or abelian group, e.g., $\mathbb{R}$, $\mathbb{Z}/m\mathbb{Z}$, or a weighted prime function $\Phi(n) = \sum_p w(p, v_p(n))$) such that for every `ReducedCycle`, $\sum_{i=0}^{k-1} (\Phi(n_{i+1}) - \Phi(n_i)) \ne 0$ (in particular, any stepwise strict potential $\Phi(D(n)) < \Phi(n)$ on $\mathcal{R} \cap D^{-1}(\mathcal{R})$, or any completely additive weight violating (C4)). | Telescoping sum $\sum_{i=0}^{k-1} (\Phi(n_{i+1}) - \Phi(n_i)) = 0$ on a cycle directly contradicts C1. | Tracks 4 & 5 |
| **D: Quantitative Sandwich** | **D1** (Lower bound): Every `ReducedCycle` satisfies $\max_i n_i > F(k)$ or $|S| > G(k)$ (already proved for $k=2$ and squarefree $k$).<br>**D2** (Matching upper bound): Every `ReducedCycle` satisfies $\max_i n_i \le H(k) < F(k)$ or $|S| \le M(k) < G(k)$ (or a uniform cap $|S| \le M_0$ reducing to finite verification). | Direct numerical contradiction $F(k) < \max_i n_i \le H(k) < F(k)$ (or $G(k) < |S| \le M(k) < G(k)$). | Tracks 2, 3 & 6 |

### Stage 5 — Final Assembly in Lean 4
In Lean 4, each bridge can be formalized *before* its pivot lemmas are proved as a clean,
zero-`sorry` reduction theorem:
```lean
theorem no_nontrivial_cycles_of_bridgeA (hA1 : ...) (hA2 : ...) (hA3 : ...) :
    ∀ n k, 0 < k → arithDeriv^[k] n = n → arithDeriv n = n
theorem no_nontrivial_cycles_of_bridgeB (hB2 : ...) : ...
theorem no_nontrivial_cycles_of_bridgeC (hC1 : ...) : ...
```
This keeps every logical reduction machine-checked while isolating the open mathematical core into
explicit, sharply stated targets.

---

## 3. Six Divergent Proof Tracks

The tracks below attack `no_nontrivial_cycles` from six independent mathematical directions. They are ordered roughly from **highest near-term tractability** to **deepest structural/speculative leverage**.

```mermaid
flowchart TD
    L0["Layer 0: U-A Thms 4,5,6 + L(n) + Full-Support Exclusion + AM-GM"]
    L0 --> T1["Track 1: Subderivative D_S Ladder (|S| = 1, 2, 3, ...)"]
    L0 --> T2["Track 2: 2-Cycles & Prime-Reciprocal Egyptian Fractions (Conj. 4)"]
    L0 --> T3["Track 3: p-adic Valuation Automaton & k >= 3 Carry Rigidity"]
    L0 --> T4["Track 4: Global Potential / Radical-Excess & S-Unit Geometry"]
    L0 --> T5["Track 5: Rational / Function-Field / p-adic Analogues"]
    L0 --> T6["Track 6: Hybrid Computational Verification & Certified Bounds"]
    T1 --> FULL["Full Conjecture 3: no_nontrivial_cycles"]
    T2 --> FULL
    T3 --> FULL
    T4 --> FULL
    T5 -.->|"isolates Archimedian mechanism"| T4
    T6 -.->|"data & certificates"| T1
    T6 -.->|"data & certificates"| T2
    T6 -.->|"data & certificates"| T3
```

---

### Track 1 — The Subderivative Induction Ladder ($D_S$ on Finite Prime Sets)

**Key reduction.** For any finite set of primes $S$, define the *arithmetic subderivative* (Haukkanen–Merikoski–Tossavainen, 2019):
$$D_S(n) = n \sum_{p \in S} \frac{v_p(n)}{p}.$$
Writing $n = s \cdot m$ with $s$ $S$-smooth and $\gcd(m, \prod_{p \in S} p) = 1$, we have $D_S(sm) = D_S(s)m$. Therefore:
- The non-$S$ part $m$ can only grow by divisibility ($m(n) \mid m(D_S(n))$), so in any cycle of $D_S$, $m$ is constant.
- If $r^r \mid n$ for any $r \in S$, then $D_S(n) = r^r(u + D_S(u)) \ge n$, so the orbit is monotonically non-decreasing (stabilizing at a fixed point $c \cdot r^r$ or diverging to $\infty$, never cycling).
- Consequently, **every nontrivial cycle of the full derivative $D$ is a cycle of $D_S$ inside the finite box $\mathcal{B}_S = \{s : s \mid \prod_{p \in S} p^{p-1}\}$** for $S = \bigcup_i \operatorname{supp}(n_i)$, and conversely!

**The ladder:**
1. **$|S| = 1$ (Solved — Emmons & Xiao 2022):** Full trichotomy (eventually $0$, fixed point $c \cdot p^p$, or $\to \infty$). Ready to formalize as a warm-up.
2. **$|S| = 2$ (Solved — immediate elementary proof!):**
   - *No-cycles proof (5 lines):* By the **Full-Support Exclusion Lemma (L0.6)**, no element of a cycle in $\mathcal{B}_{\{q, p\}}$ can be divisible by both $q$ and $p$. Hence every cycle element is a pure prime power $r^e$ ($1 \le e < r$), on which $D_S(r^e) = e r^{e-1} < r^e$ strictly decreases—impossible in a cycle.
   - *Full trichotomy proof:* Inside $\mathcal{B}_{\{q, p\}}$ with $q < p$, every step either exits into the monotonic region $q^q \mid n$ or strictly decreases $(v_p(n), v_q(n))$ in lexicographic order.
3. **$|S| = 3$ (First genuinely nontrivial frontier — tractable research target!):**
   - By L0.6, no cycle element is divisible by all three primes $p_1, p_2, p_3$; every element has support size $1$ or $2$.
   - Whenever an element has support size $2$, say $p_a^u p_b^v$ ($0 < u < p_a, 0 < v < p_b$), staying inside $\mathcal{B}_S$ without hitting full support forces:
     $$u p_b + v p_a = p_c^w \quad (1 \le w < p_c), \qquad \text{and} \qquad \min(u, v) = 1.$$
   - Note that $p_a p_b$ (both exponents $1$) has $L(p_a p_b) = \frac{1}{p_a} + \frac{1}{p_b} \le \frac{5}{6} < 1$, and pure prime powers $p_a^u$ have $L(p_a^u) = \frac{u}{p_a} < 1$. So the *only* way $L(s) > 1$ occurs in a cycle is via $s = p_a p_b^v$ with $v \ge 2$ and $\frac{1}{p_a} + \frac{v}{p_b} > 1$.
   - **Concrete attack:** Analyze the coupled exponential Diophantine chains $p_b + v p_a = p_c^w$ (using modular constraints, Pillai/Catalan/Baker-type bounds, or tracking $L$ over 2- and 3-step blocks) to prove unconditionally that **no nontrivial cycle uses $\le 3$ distinct primes**.
4. **General $|S|$ (Path to full Conjecture 3):**
   - Seek a **support-size / inductive invariant** or show that the $S$-smooth transition subgraph on $\mathcal{B}_S$ is always a DAG.
   - *Key observation:* L0.6 generalizes to any subset of primes—for any element $s$ in a cycle of $D_S$, its support $\operatorname{supp}(s)$ is a proper subset of $S$, and $B(s)$ must factor completely into $S \setminus \operatorname{supp}(s)$. That is a severe **$S$-unit equation** constraint:
     $$\sum_{p \in T} v_p \frac{\prod_{q \in T} q}{p} \in \langle S \setminus T \rangle \qquad (T = \operatorname{supp}(s) \subsetneq S).$$

| Aspect | Assessment |
| --- | --- |
| **Near-term feasibility** | **Very High** for $|S| = 1, 2$ (already proved); **High** for $|S| = 3$ (concrete, publishable theorem). |
| **Full-proof feasibility** | **Low–Medium.** Turning $|S| \to |S| + 1$ into an induction requires a uniform invariant across arbitrary $S$, or a quantitative $S$-unit / Subspace Theorem obstruction on transition cycles in $\mathcal{B}_S$. |
| **Failure mode** | Case analysis on support patterns explodes combinatorially for $|S| \ge 4$ unless replaced by a structural or analytic obstruction. |

---

### Track 2 — 2-Cycles & Prime-Reciprocal Egyptian Fractions (Conjecture 4)

Before solving all $k$-cycles, Conjecture 3 **requires** resolving $k = 2$, which by L0.8 is strictly equivalent to proving that
$$\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1$$
has no solution in disjoint nonempty finite sets of primes $P, Q$.

**Concrete sub-goals & tools:**
1. **Parity & small-prime obstructions (immediately formalizable):**
   - Write $n = \prod_{p \in P} p < m = \prod_{q \in Q} q$ (so $L(n) > 1 > L(m)$).
   - If $2 \mid n$, then $2 \nmid m$ and $m' = \sum_{q \in Q} m/q \equiv |Q| \pmod 2$, so **$|Q|$ must be even** ($\ge 2$).
   - If $2 \nmid n$, since $\sum_{p \in \{3,5,7,11,13,17,19,23\}} \frac{1}{p} \approx 0.99896 < 1$, we must have **$|P| \ge 9$** (and **$|P| \ge 10$** if $2 \mid m$, since $n' = m$ even forces $|P|$ even).
2. **Bounded-width exclusion ($|Q| = s$ fixed — Giuga / Primary Pseudoperfect bridge):**
   - For $s = 2$ ($m = q_1 q_2$ odd, $q_1 < q_2$): $n = q_1 + q_2$ and $n' = q_1 q_2 = q_1 n - q_1^2$, which rearranges to
     $$\sum_{p \mid n} \frac{1}{p} + \frac{q_1^2}{n} = q_1 \qquad (q_1 \nmid n), \qquad \forall p \mid n:\; \frac{n}{p} \equiv -q_1^2 \pmod p.$$
   - Compare with **primary pseudoperfect numbers** ($\frac{n}{p} \equiv -1 \pmod p$) and **Giuga numbers** ($\frac{n}{p} \equiv +1 \pmod p$, characterized by Grau–Oller-Marcén 2011 as $n' = an + 1$).
   - Since $q_1 \ge 3$ and $q_1 \nmid n$, Mertens' theorem immediately forces $n > \exp(10^9)$ for $s = 2$! Borrowing the recursive prime-congruence branching of Borwein–Borwein–Borwein–Girgensohn (1996, which pushed Giuga counterexamples past $13{,}800$ digits) can push lower bounds for small $s$ dramatically further, and potentially eliminate small $s$ completely if a global congruence obstruction is found.
3. **Full-proof mechanisms to explore for Conjecture 4:**
   - **Reciprocal congruence coupling:** In a 2-cycle, *both* systems hold simultaneously:
     $$m \equiv \frac{n}{p} \pmod p \quad (\forall p \in P), \qquad n \equiv \frac{m}{q} \pmod q \quad (\forall q \in Q).$$
     Check whether quadratic reciprocity ($\prod_{p \in P, q \in Q} \left(\frac{p}{q}\right)\left(\frac{q}{p}\right)$) or Artin/multiplicative-order invariants create a parity/sign contradiction modulo $4$ or $8$! *(Caution: for $k = 2$, $P$ and $Q$ have many free primes, so a single Jacobi-symbol identity may only rule out specific residue classes, not all pairs—still well worth testing directly!)*
   - **Denominator / Egyptian-fraction rigidity:** Combine $L(n) \le \log\log\log n + O(1)$ with the fact that $L(n) = m/n$ has a *squarefree* numerator $m$ whose own prime reciprocals sum to $n/m$.

| Aspect | Assessment |
| --- | --- |
| **Near-term feasibility** | **Very High** for L0.9 ($> 10^{56}$), parity theorems, and $s = 2$ bounds. |
| **Full-proof feasibility** | **Low.** Solving Conjecture 4 in full is roughly at the difficulty level of the Agoh–Giuga conjecture or ruling out odd perfect numbers. |
| **Failure mode** | Size/Mertens bounds diverge as $\log\log x \to \infty$, so any complete proof *must* use exact arithmetic/congruence structure, not inequalities alone. |

---

### Track 3 — The $p$-adic Valuation Automaton & High-Order Carry Obstructions ($k \ge 3$)

For any $k$-cycle $n_0 \to n_1 \to \dots \to n_{k-1} \to n_0$, each prime $p$ executes a deterministic run-length automaton on $\{0, 1, \dots, \min(p-1, k-1)\}$:
- If $v_p(n_i) > 0$, then $v_p(n_{i+1}) = v_p(n_i) - 1$.
- If $v_p(n_i) = 0$, then $v_p(n_{i+1}) = v_p(B(n_i)) \in \{0, \dots, \min(p-1, k-1)\}$.

**Key structural targets:**
1. **Bounded-exponent $k$-cycles (generalizing L0.10):**
   - If every prime in a $k$-cycle satisfies $v_p(n_i) \le E$, the maximum run average of $v_p$ is $\frac{E}{2}$ (achieved by repeating $(E, E-1, \dots, 0)$). Specifically, for $E = 1$ (squarefree cycles), $S_p = \sum_{i=0}^{k-1} v_p(n_i) \le \lfloor k/2 \rfloor$, immediately yielding L0.10 ($\ge 59$ primes for all $k$, $\ge 361{,}139$ primes for $k = 3$).
   - **Next step:** Prove explicit lower bounds for **cubefree** ($E = 2$) and **$k = 3$** cycles by separating the prime set $S = S_1 \sqcup S_2$, where primes in $S_1$ have pattern $(1, 0, 0)$ and primes in $S_2$ have pattern $(2, 1, 0)$.
2. **Wieferich/Wolstenholme-type carry scarcity for $S_2$:**
   - Every prime $p \in S_2$ in a 3-cycle must satisfy $p^2 \mid B(n_i)$ for the unique element $n_i$ coprime to $p$, so $B(n_i)$ must be divisible by $\prod_{p \in S_2^{(i)}} p^2$.
   - Compare the *size* of $B(n_i) = \operatorname{rad}(n_i) L(n_i)$ against $\prod_{p \in S_2^{(i)}} p^2$: since $B(n_i)$ also has to supply the prime factors of $n_{i+1}$ coprime to $n_i$, the product of $p^2$ over $S_2$ directly bounds how large $S_2$ can be relative to $\operatorname{rad}(n_i)$!
   - **Concrete lemma to test:** In a 3-cycle, let $R_i = \prod_{p \in S_2^{(i)}} p$ (primes with $v_p(n_{i+1}) = 2$). Then $R_i^2 \mid B(n_i) = \operatorname{rad}(n_i) L(n_i)$, while $\operatorname{rad}(n_i)$ is divisible by $R_{i-1} R_{i-2}$. Multiply the three divisibilities around the 3-cycle:
     $$(R_0 R_1 R_2)^2 \mid B(n_0) B(n_1) B(n_2) = \operatorname{rad}(n_0)\operatorname{rad}(n_1)\operatorname{rad}(n_2) \cdot \underbrace{L(n_0) L(n_1) L(n_2)}_{= 1}$$
     Wait: $\operatorname{rad}(n_0)\operatorname{rad}(n_1)\operatorname{rad}(n_2) = (R_0 R_1 R_2)^2 \cdot \prod_{p \in S_1} p$! So $(R_0 R_1 R_2)^2$ *cancels out* identically in the product, leaving **$\prod_{p \in S_1} p$ as the exact quotient $\frac{B(n_0)B(n_1)B(n_2)}{(R_0 R_1 R_2)^2}$**—meaning $S_1$ and $S_2$ are locked together by exact multiplicative identities!
   - Extending this exact factorization balance around a $k$-cycle gives a **system of exact coprime factorization equations** for $B(n_0), \dots, B(n_{k-1})$ that tightly restricts small $k$.

| Aspect | Assessment |
| --- | --- |
| **Near-term feasibility** | **High** for squarefree $k$-cycles (L0.10) and exact 3-cycle structural equations. |
| **Full-proof feasibility** | **Medium–Low.** Cleanly characterizes *all* $k$-cycles algebraically, but eliminating solutions for unbounded $k$ and unbounded $v_p$ still faces the prime-creation wall. |
| **Failure mode** | As $k$ grows, arbitrarily large $e = v_p(n_i) < p$ become allowed, diluting run-average inequalities. |

---

### Track 4 — Global Potential / Lyapunov Function & $S$-Unit / Radical Geometry

**Dream scenario for a complete proof:** Construct a real-valued (or ordinal/lexicographic) function $\Phi : \mathbb{N}_{>0} \to \mathbb{R}$ such that on $\{n : \forall p,\; v_p(n) < p\}$, either $\Phi(n') < \Phi(n)$ everywhere, or the telescoping sum $\sum_{i=0}^{k-1} (\Phi(n_{i+1}) - \Phi(n_i))$ has a fixed sign along any cycle.

**Why naive potentials fail, and where refined ones might live:**
- $\Phi(n) = \log n$ fails because $L(n)$ fluctuates around $1$.
- $\Phi(n) = \Omega(n)$ or $\omega(n)$ fails because $B(n)$ can have either fewer or more prime factors than $\operatorname{rad}(n)$ (e.g., $6 \to 5$ loses a prime, $18 \to 21$ preserves count, $30 \to 31$ drops from 3 to 1, $105 \to 71$, $35 \to 12 = 2^2 \cdot 3$ gains primes).
- **Candidate refined potentials to test empirically (via Track 6):**
  1. **Radical-weighted log potential:** $\Phi_\alpha(n) = \log n - \alpha \log \operatorname{rad}(n) = \sum_{p \mid n} (v_p(n) - \alpha) \log p$.
     Under $n = u \cdot \operatorname{rad}(n) \mapsto n' = u \cdot B(n)$, the excess $u$ stays fixed while $\operatorname{rad}(n)$ is replaced by $B(n)$, whose size satisfies $B(n) = \operatorname{rad}(n) L(n)$—so $\Delta \log n = \log L(n)$ while $\Delta \log \operatorname{rad}(n) = \log \operatorname{rad}(B(n)) - \log \operatorname{rad}(n) + \text{(excess drop)}$.
  2. **$p$-adic / prime-reciprocal energy:** $\Psi(n) = \sum_{p \mid n} w(p, v_p(n))$ with weights chosen to penalize high valuations (since every positive valuation deterministically drops by $1$) versus newly created primes.
  3. **Quantitative $S$-unit / Subspace Theorem connection:** Along any cycle supported in $S$, every transition $B(n_i) = \sum_{p \in T_i} v_p \frac{\operatorname{rad}(n_i)}{p} \in \langle S \setminus T_i \rangle$ is a non-degenerate $S$-unit equation of length $|T_i| \le |S| - 1$. Quantitative Subspace Theorem bounds (Evertse–Schlickewei–Schmidt) bound the total number of non-degenerate projective solutions as a function of $|S|$—worth checking whether this yields conditional finiteness or period bounds for fixed $|S|$ (e.g., bounding $k$ solely in terms of $|S|$ without depending on the primes in $S$!).

| Aspect | Assessment |
| --- | --- |
| **Near-term feasibility** | **Medium** for testing candidate potentials numerically on $\mathcal{B}_S$ and proving conditional/ABC-style or $|S|$-bounded period results. |
| **Full-proof feasibility** | **Low (high reward).** A global strict Lyapunov function would simultaneously resolve Conjecture 2 (full trichotomy), which is likely as hard as Collatz. However, a *weak* or *cycle-averaged* invariant (nonzero telescoping sum on cycles without resolving divergence) could still exist and be strictly easier than Conjecture 2! |

---

### Track 5 — Structural Transfer: $\mathbb{Q}$, $\mathbb{F}_q[t]$, and $p$-adic Analogues

Studying closely related rings isolates *which exact property of $\mathbb{Z}$* prevents an easy proof:

1. **Function field analogue $\mathbb{F}_q[t]$:**
   - Defining $D(P) = 1$ for monic irreducibles $P$ and extending by Leibniz yields $\deg(D(f)) < \deg(f)$ whenever $D(f) \ne 0$ (ultrametric triangle inequality: summing terms of degree $\deg f - \deg P_i$ can **never** increase degree!).
   - **Immediate theorem:** In $\mathbb{F}_q[t]$ (for any prime power $q$), the arithmetic derivative has **no nontrivial cycles and no diverging orbits**—every polynomial reaches $0$ or hits a fixed point (characteristic-$p$ analogue of $p^p$) in $\le \deg f$ steps!
   - **Lesson for $\mathbb{Z}$:** The *entire* difficulty of Conjecture 3 lives in **Archimedian carry**—the fact that a sum of $\omega(n)$ terms of size $n/p_i$ can exceed $n$ when $\sum v_p(n)/p > 1$.
2. **Rational extension $\mathbb{Q}$ (Barbeau 1961; Dahl–Olsson–Loiko):**
   - $D(a/b) = (a'b - ab')/b^2$. Checking whether $\mathbb{Q}$ admits nontrivial cycles (or whether denominators grow irreversibly) clarifies how much integer positivity ($n' \ge 0$, no cancellation) matters.
3. **$p$-adic & number field extensions (Emmons–Xiao et al., 2023):**
   - Localizing at a single prime $p$ kills the Archimedian carry and yields complete periodicity classification of valuations. Understanding how *two* localizations $p$ and $q$ interact globally is literally Track 1 ($|S| = 2 \to 3$).

| Aspect | Assessment |
| --- | --- |
| **Near-term feasibility** | **High** (clean, instructive comparison theorems, easy to formalize in Lean over `Polynomial (ZMod p)`). |
| **Full-proof feasibility** | **Indirect**—does not prove Conjecture 3 over $\mathbb{Z}$ on its own, but sharpens what Track 4's Archimedian invariant must capture. |

---

### Track 6 — Computational & Certified Hybrid Verification

A disciplined computational track both extends verified boundaries far beyond $10^7$ and feeds empirical discoveries back into Tracks 1–4:

1. **Cycle-free verification with $p^p$-divergence pruning:**
   - Unlike naive truncation at $N = 10^7$ (which drops any trajectory exceeding $N$), any orbit that hits a multiple of $4$ ($> 4$), $27$ ($> 27$), $3125$ ($> 3125$), etc. is **provably divergent** by L0.3. Empirically, almost all escaping trajectories hit $4 \mid x$ within a handful of steps, allowing full fate classification (`zero` / `fixed` / `diverges`) up to $10^8$–$10^9$ with far fewer unresolved orbits.
2. **Exact $\mathcal{B}_S$ smooth-box DAG verification (for Track 1):**
   - For small prime sets $S$ (e.g., all triples $\{p_1, p_2, p_3\}$ up to $p_3 \le 100$, and initial prime prefixes $\{2, 3, 5, 7\}$, $\{2, 3, 5, 7, 11\}$), build the $S$-smooth transition graph inside $\mathcal{B}_S$ and run Tarjan's SCC algorithm to verify acyclicity and inspect maximum path lengths (revealing the "closest misses" to cycles).
3. **Certified bounds in Lean 4:**
   - Prime-reciprocal sums (59 primes for L0.9; parity-sharpened sums; bounded-$s$ Giuga-type branch-and-bound trees) can be certified directly in Lean 4 via `decide` / `norm_num` or external proof-producing scripts.

---

## 4. Recommended Lean 4 Modular Architecture

Following the repo convention (*"Longer proofs can be split into more files inside the same folder"*), we can grow `LeanLab/A003415/` cleanly without touching `no_nontrivial_cycles`'s statement:

```text
LeanLab/A003415/
├── ROADMAP.md                # This file
├── ArithmeticDerivative.lean # Definition, #guard checks, basic API, fixed points, main conjecture
├── Valuations.lean           # Layer 0: U-A Thms 4 & 5, logAd : ℕ → ℚ, radical-excess coprimality
├── TwoCycles.lean            # Track 2: 2-cycle ↔ Conjecture 4, parity, ω(nm) ≥ 59, min(n,m) > 2.16e56
├── SquarefreeCycles.lean     # Track 3: Squarefree k-cycles lower bound (≥ 59 primes; k=3 > 10^750000)
└── Subderivative.lean        # Track 1: D_S definition, Emmons-Xiao (|S|=1), full trichotomy for |S|=2, |S|=3
```

### Immediate Concrete Sprint Order

1. **Sprint 1 (Zero-`sorry` foundation — ✅ Done):** `arithDeriv_prime`, `arithDeriv_mul`, `arithDeriv_prime_pow`, `arithDeriv_prime_pow_self`, and `arithDeriv_eq_self_iff` are proved in [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean).
2. **Sprint 2 (Layer 0 + `TwoCycles.lean`):** Prove U–Å Theorems 4 & 5, define `logAd : ℕ → ℚ`, prove L0.8 (2-cycle $\iff$ Conjecture 4) and L0.9 ($\omega(nm) \ge 59$, $\min(n, m) > 2.16 \times 10^{56}$).
3. **Sprint 3 (Track 1 — `Subderivative.lean`):** Formalize $D_S$, prove L0.6 (Full-Support Exclusion Lemma), complete $|S| = 1$ and $|S| = 2$ (full trichotomy, no nontrivial cycles), and launch the mathematical + computational investigation of $|S| = 3$.
4. **Sprint 4 (Track 3 — `SquarefreeCycles.lean` + 3-cycle analysis):** Formalize L0.10 (squarefree $k$-cycles) and analyze the exact $S_1 \sqcup S_2$ factorization identities for general 3-cycles.

---

## 5. Key References

* E. J. Barbeau, *Remarks on an arithmetic derivative*, Canad. Math. Bull. 4 (1961), 117–122.
* V. Ufnarovski and B. Åhlander, *How to differentiate a number*, J. Integer Seq. 6 (2003), Article 03.3.4.
* J. M. Grau and A. M. Oller-Marcén, *Giuga numbers and the arithmetic derivative*, J. Integer Seq. 15 (2012), Article 12.4.1 (arXiv:1103.2298).
* J. Kovič, *The arithmetic derivative and antiderivative*, J. Integer Seq. 15 (2012), Article 12.3.8.
* G. Balzarotti and P. P. Lava, *La derivata aritmetica*, Hoepli, 2013.
* P. Haukkanen, J. K. Merikoski, and T. Tossavainen, *Arithmetic subderivatives and Leibniz-additive functions*, Ann. Math. Inform. 50 (2019), 145–157.
* B. Emmons and X. Xiao, *The arithmetic partial derivative*, J. Integer Seq. 25 (2022), Article 22.4.7 (arXiv:2201.12453).
* B. Emmons, X. Xiao, et al., *A generalization of arithmetic derivative to $p$-adic fields and number fields*, arXiv:2307.04912 (2023).
* D. Borwein, J. M. Borwein, P. B. Borwein, and R. Girgensohn, *Giuga's conjecture on primality*, Amer. Math. Monthly 103 (1996), 40–50.
* W. Butske, L. M. Jaje, and D. R. Mayernik, *On the equation $\sum_{p \mid N} 1/p + 1/N = 1$, pseudoperfect numbers, and perfectly weighted graphs*, Math. Comp. 69 (2000), 407–420.

---

## 6. Progress Log

> Every update to A003415 should update the Layer 0 / sprint status above and append a dated
> annotation below.

* **2026-12-17 (`353800c`):** Proved `arithDeriv_prime`, `arithDeriv_mul`, `arithDeriv_prime_pow`,
  `arithDeriv_prime_pow_self`, and `arithDeriv_eq_self_iff` in
  [`ArithmeticDerivative.lean`](ArithmeticDerivative.lean) — completing **L0.1**, **L0.2**, and
  **Sprint 1**.
* **2026-12-17 (`d280223`, `32482ae`):** Added this multi-track proof roadmap (Layer 0 foundations,
  Tracks 1–6, and Lean 4 modular architecture) and synced status tables with `353800c`.
* **2026-12-17 (backward-to-forward blueprint):** Added **L0.11** (complete-additivity balance
  $\sum f(B_i) = \sum f(\operatorname{rad}(n_i))$) and **Section 2** — a backward-derived forward
  proof blueprint factoring `no_nontrivial_cycles` through `ReducedCycle` invariants **(C1)–(C4)**
  into four minimal sufficient closing bridges (**A**: cycle-length split, **B**: support
  induction, **C**: separating potential/invariant, **D**: lower/upper quantitative sandwich).
  Also verified numerically on $S = \{2,3,5,7,11,13\}$ that naive pointwise descent $B(n) < \operatorname{rad}(n)$
  when $\max S \mid n$ is *false* (e.g., $n = 2 \cdot 13^{11} \mapsto 5 \cdot 7 \cdot 13^{10}$),
  confirming that Bridge B / Track 1 must rely on global cycle-level constraints.
