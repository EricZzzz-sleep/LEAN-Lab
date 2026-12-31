# LEAN-Lab

[![Lean Action CI](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.34.0--rc2-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.34.0--rc2-blueviolet)](https://github.com/leanprover-community/mathlib4)

Lean 4 formalizations of undergraduate mathematics lecture notes, built on
[Mathlib](https://github.com/leanprover-community/mathlib4):

* **MATH 147 — Calculus 1** (Chapters 1–7): all **121 / 121** theorems completely proved in
  [`MATH147/Calculus1.lean`](MATH147/Calculus1.lean) with **0 `sorry`**.
* **MATH 146 — Linear Algebra 1** (Chapters 1–8 & Appendices, from Laurent W. Marcoux's
  *Math 146 Notes - Linear Algebra*): all **122 / 122** theorems completely proved in
  [`MATH146/LinearAlgebra1.lean`](MATH146/LinearAlgebra1.lean) with **0 `sorry`**.
* **MATH 148 — Calculus 2** (Chapters 1–7): all **116** theorems formalized in
  [`MATH148/Calculus2.lean`](MATH148/Calculus2.lean) (proofs currently left as `sorry`).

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

| Chapter | Topic | Proved | Status |
| :---: | --- | :---: | --- |
| 1 | The Axiom of Choice, posets and Zorn's Lemma | 2 / 2 | ✅ Complete |
| 2 | Vector spaces and subspaces | 13 / 13 | ✅ Complete |
| 3 | Linear spans and linear independence | 2 / 2 | ✅ Complete |
| 4 | Bases and dimension | 19 / 19 | ✅ Complete |
| 5 | Linear transformations and matrices | 31 / 31 | ✅ Complete |
| 6 | Matrix operations and systems of linear equations | 21 / 21 | ✅ Complete |
| 7 | Determinants | 23 / 23 | ✅ Complete |
| 8 | An introduction to eigenvalues and eigenvectors | 11 / 11 | ✅ Complete |
| | **Total** | **122 / 122** | ✅ **Complete (0 `sorry`)** |

Counts are Lean theorems; a result with several parts in the notes may be several theorems.
All names live in the `MATH146` namespace inside
[`MATH146/LinearAlgebra1.lean`](MATH146/LinearAlgebra1.lean).

### MATH 148 — Calculus 2

| Chapter | Topic | Proved | Status |
| :---: | --- | :---: | --- |
| 1 | The Riemann Integral | 0 / 27 | ⏳ Formalized (`sorry`) |
| 2 | Methods of Integration | 0 / 21 | ⏳ Formalized (`sorry`) |
| 3 | Applications of the Definite Integral | 0 / 6 | ⏳ Formalized (`sorry`) |
| 4 | Parametric and Polar Curves | 0 / 7 | ⏳ Formalized (`sorry`) |
| 5 | Differential Equations | 0 / 4 | ⏳ Formalized (`sorry`) |
| 6 | Sequences and Series of Real Numbers | 0 / 25 | ⏳ Formalized (`sorry`) |
| 7 | Sequences and Series of Functions | 0 / 26 | ⏳ Formalized (`sorry`) |
| | **Total** | **0 / 116** | ⏳ **Formalized (116 `sorry`)** |

All names live in the `MATH148` namespace inside [`MATH148/Calculus2.lean`](MATH148/Calculus2.lean).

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
| [`MATH146/LinearAlgebra1.lean`](MATH146/LinearAlgebra1.lean) | Chapters 1–8 + Appendices (all 122 MATH 146 / Linear Algebra 1 theorems, 0 `sorry`) |
| [`MATH148/Calculus2.lean`](MATH148/Calculus2.lean) | Chapters 1–7 (116 MATH 148 / Calculus 2 theorems formalized, proofs `sorry`) |
| [`lakefile.toml`](lakefile.toml) | Build configuration and Mathlib version |
| [`.github/workflows`](.github/workflows) | CI, releases and dependency updates |

## Maintenance

* **API docs:** CI builds and publishes them to GitHub Pages once **Settings → Pages → Source** is
  set to "GitHub Actions". Until then, that step is skipped.
* **Dependency updates:** run the **Update Dependencies** workflow from the Actions tab. To let it
  open pull requests, turn on **Settings → Actions → General → Allow GitHub Actions to create and
  approve pull requests**.
