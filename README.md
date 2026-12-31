# LEAN-Lab

[![Lean Action CI](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.34.0--rc2-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.34.0--rc2-blueviolet)](https://github.com/leanprover-community/mathlib4)

Lean 4 formalizations of undergraduate mathematics lecture notes, built on
[Mathlib](https://github.com/leanprover-community/mathlib4):

* **MATH 147 — Calculus 1** (Chapters 1–7): all **121 / 121** theorems completely proved in
  [`MATH147/Calculus1.lean`](MATH147/Calculus1.lean) with **0 `sorry`**.
* **MATH 146 — Linear Algebra 1** (Chapters 1–8 & Appendices A1–A8, from Laurent W. Marcoux's
  *Math 146 Notes - Linear Algebra*): all **122** theorem statements formalized in
  [`MATH146/LinearAlgebra1.lean`](MATH146/LinearAlgebra1.lean) (proofs currently left as `sorry`).

Every theorem is stated in Lean and named by a short form of its formal name (e.g. `heine_cantor`),
not by its number in the notes.

**Contents:** [Progress](#progress) ·
[Getting started](#getting-started) · [Project layout](#project-layout) ·
[Maintenance](#maintenance)

## Progress

### MATH 147 — Calculus 1

| Chapter | Topic | Proved | Status |
| :---: | --- | :---: | --- |
| 1 | Logic, induction, and the axioms of ℝ | 9 / 9 | ✅ Complete |
| 2 | Completeness: sup, inf, Archimedes, density | 13 / 13 | ✅ Complete |
| 3 | Sequences | 25 / 25 | ✅ Complete |
| 4 | Functions and limits of functions | 14 / 14 | ✅ Complete |
| 5 | Continuity | 16 / 16 | ✅ Complete |
| 6 | Differentiation | 34 / 34 | ✅ Complete |
| 7 | Taylor's theorem and Newton's method | 10 / 10 | ✅ Complete |
| | **Total** | **121 / 121** | ✅ **Complete (0 `sorry`)** |

All names live in the `MATH147` namespace inside [`MATH147/Calculus1.lean`](MATH147/Calculus1.lean).

### MATH 146 — Linear Algebra 1

| Chapter | Topic | Stated (`sorry`) | Status |
| :---: | --- | :---: | --- |
| 1 | The Axiom of Choice, posets and Zorn's Lemma (+ A1) | 0 / 2 | 📝 Statements only |
| 2 | Vector spaces and subspaces | 0 / 13 | 📝 Statements only |
| 3 | Linear spans and linear independence | 0 / 2 | 📝 Statements only |
| 4 | Bases and dimension | 0 / 19 | 📝 Statements only |
| 5 | Linear transformations and matrices (+ A5) | 0 / 31 | 📝 Statements only |
| 6 | Matrix operations and systems of linear equations (+ A6) | 0 / 21 | 📝 Statements only |
| 7 | Determinants (+ A7) | 0 / 23 | 📝 Statements only |
| 8 | An introduction to eigenvalues and eigenvectors | 0 / 11 | 📝 Statements only |
| | **Total** | **0 / 122** | 📝 **All 122 statements formalized** |

Counts are Lean theorems; a result with several parts in the notes may be several theorems.
All names live in the `MATH146` namespace inside
[`MATH146/LinearAlgebra1.lean`](MATH146/LinearAlgebra1.lean).

## Getting started

Install [elan](https://github.com/leanprover/elan), which picks up the Lean version pinned in
[`lean-toolchain`](lean-toolchain). Then:

```sh
git clone https://github.com/EricZzzz-sleep/LEAN-Lab.git
cd LEAN-Lab
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Project layout

| Path | Contents |
| --- | --- |
| [`MATH147/Calculus1.lean`](MATH147/Calculus1.lean) | Chapters 1–7 (all 121 MATH 147 / Calculus 1 theorems, 0 `sorry`) |
| [`MATH146/LinearAlgebra1.lean`](MATH146/LinearAlgebra1.lean) | Chapters 1–8 + Appendices (all 122 MATH 146 / Linear Algebra 1 theorem statements) |
| [`lakefile.toml`](lakefile.toml) | Build configuration and Mathlib version |
| [`.github/workflows`](.github/workflows) | CI, releases and dependency updates |

## Maintenance

* **API docs:** CI builds and publishes them to GitHub Pages once **Settings → Pages → Source** is
  set to "GitHub Actions". Until then, that step is skipped.
* **Dependency updates:** run the **Update Dependencies** workflow from the Actions tab. To let it
  open pull requests, turn on **Settings → Actions → General → Allow GitHub Actions to create and
  approve pull requests**.
