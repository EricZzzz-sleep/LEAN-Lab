# LEAN-Lab

Lean 4 formalizations of the results from the MATH 147 lecture notes (calculus 1, advanced
level), built on [Mathlib](https://github.com/leanprover-community/mathlib4).

## What's here

The theorems from the notes are stated chapter by chapter and tagged with their numbers from
the notes (e.g. "Theorem 2.3"). They are split across two files so that the chapters being
worked on recheck quickly:

* [`MATH147/Basic.lean`](MATH147/Basic.lean): Chapters 1–2
* [`MATH147/Rest.lean`](MATH147/Rest.lean): Chapters 3–7

The chapters are:

1. Logic, induction, and the axioms of ℝ
2. Completeness: sup, inf, Archimedes, density
3. Sequences
4. Functions and limits of functions
5. Continuity
6. Differentiation
7. Taylor's theorem and Newton's method

Each statement starts as `sorry`, and the proofs are filled in one at a time.

## Progress

Proved so far (all of Chapter 1, and the start of Chapter 2):

| Result | Lean name |
| --- | --- |
| Theorem 1.2: $\sqrt{2}$ is irrational | `no_rat_sq_eq_two` |
| Theorem 1.3: Principle of Mathematical Induction (predicate form) | `pmi` |
| Theorem 1.3: Principle of Mathematical Induction (set form) | `pmi_set` |
| Theorem 1.4: Well-Ordering Principle | `wop` |
| Theorem 1.9: Triangle inequality | `triangle_ineq` |
| Theorem 1.10(a): $\lvert a - b\rvert \le \lvert a - c\rvert + \lvert c - b\rvert$ | `abs_sub_le_insert` |
| Theorem 1.10(b): Reverse triangle inequality | `reverse_triangle_ineq` |
| Theorem 1.10(c): Finite triangle inequality | `fin_sum_triangle_ineq` |
| Section 1.5: Bernoulli's inequality | `bernoulli_ineq` |
| Theorem 2.3: Uniqueness of the supremum | `isLUB_unique` |

All other statements are still `sorry`.

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain`.

```sh
lake exe cache get   # download prebuilt Mathlib
lake build
```

## GitHub configuration

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

After following the steps above, you can remove this section from the README file.
