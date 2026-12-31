# LEAN-Lab

[![Lean Action CI](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.34.0--rc2-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.34.0--rc2-blueviolet)](https://github.com/leanprover-community/mathlib4)

Lean 4 formalizations of the results from the **MATH 147** lecture notes (Calculus 1, advanced
level), built on [Mathlib](https://github.com/leanprover-community/mathlib4).

Every theorem is stated in Lean and tagged with its number from the notes (e.g. "Theorem 2.3").
Each one starts as `sorry`, and the proofs are filled in one at a time.

**Contents:** [Progress](#progress) · [Proved results](#proved-results) ·
[Getting started](#getting-started) · [Project layout](#project-layout) ·
[Maintenance](#maintenance)

## Progress

| Chapter | Topic | Proved | Status |
| :---: | --- | :---: | --- |
| 1 | Logic, induction, and the axioms of ℝ | 9 / 9 | ✅ Complete |
| 2 | Completeness: sup, inf, Archimedes, density | 1 / 13 | 🚧 In progress |
| 3 | Sequences | 0 / 25 | Stated |
| 4 | Functions and limits of functions | 0 / 14 | Stated |
| 5 | Continuity | 0 / 16 | Stated |
| 6 | Differentiation | 0 / 34 | Stated |
| 7 | Taylor's theorem and Newton's method | 0 / 10 | Stated |
| | **Total** | **10 / 121** | |

Counts are Lean theorems; a result with several parts in the notes may be several theorems.

## Proved results

### Chapter 1: Logic, induction, and the axioms of ℝ

| Notes | Result | Lean name |
| --- | --- | --- |
| Theorem 1.2 | $\sqrt{2}$ is irrational | `no_rat_sq_eq_two` |
| Theorem 1.3 | Principle of Mathematical Induction (predicate form) | `pmi` |
| Theorem 1.3 | Principle of Mathematical Induction (set form) | `pmi_set` |
| Theorem 1.4 | Well-Ordering Principle | `wop` |
| Theorem 1.9 | Triangle inequality | `triangle_ineq` |
| Theorem 1.10(a) | $\lvert a - b\rvert \le \lvert a - c\rvert + \lvert c - b\rvert$ | `abs_sub_le_insert` |
| Theorem 1.10(b) | Reverse triangle inequality | `reverse_triangle_ineq` |
| Theorem 1.10(c) | Finite triangle inequality | `fin_sum_triangle_ineq` |
| Section 1.5 | Bernoulli's inequality | `bernoulli_ineq` |

### Chapter 2: Completeness

| Notes | Result | Lean name |
| --- | --- | --- |
| Theorem 2.3 | Uniqueness of the supremum | `isLUB_unique` |

All names live in the `MATH147` namespace.

## Getting started

Install [elan](https://github.com/leanprover/elan), which picks up the Lean version pinned in
[`lean-toolchain`](lean-toolchain). Then:

```sh
git clone https://github.com/EricZzzz-sleep/LEAN-Lab.git
cd LEAN-Lab
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build prints a ``declaration uses `sorry` `` warning for each theorem that is not proved yet.

## Project layout

| Path | Contents |
| --- | --- |
| [`MATH147/Basic.lean`](MATH147/Basic.lean) | Chapters 1–2 |
| [`MATH147/Rest.lean`](MATH147/Rest.lean) | Chapters 3–7 |
| [`lakefile.toml`](lakefile.toml) | Build configuration and Mathlib version |
| [`.github/workflows`](.github/workflows) | CI, releases and dependency updates |

The chapters are split across two files so that the ones being worked on recheck quickly.

## Maintenance

* **API docs:** CI builds and publishes them to GitHub Pages once **Settings → Pages → Source** is
  set to "GitHub Actions". Until then, that step is skipped.
* **Dependency updates:** run the **Update Dependencies** workflow from the Actions tab. To let it
  open pull requests, turn on **Settings → Actions → General → Allow GitHub Actions to create and
  approve pull requests**.
