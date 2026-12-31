# LEAN-Lab

[![Lean Action CI](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.34.0--rc2-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.34.0--rc2-blueviolet)](https://github.com/leanprover-community/mathlib4)

Lean 4 formalizations of the results from the **MATH 147** lecture notes (Calculus 1, advanced
level), built on [Mathlib](https://github.com/leanprover-community/mathlib4).

Every theorem is stated in Lean and named by a short form of its formal name (e.g. `heine_cantor`),
not by its number in the notes.
All **121 / 121** theorems across Chapters 1–7 are completely proved in
[`MATH147/Calculus1.lean`](MATH147/Calculus1.lean) with **0 `sorry`**.

**Contents:** [Progress](#progress) ·
[Getting started](#getting-started) · [Project layout](#project-layout) ·
[Maintenance](#maintenance)

## Progress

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

Counts are Lean theorems; a result with several parts in the notes may be several theorems.
All names live in the `MATH147` namespace inside [`MATH147/Calculus1.lean`](MATH147/Calculus1.lean).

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
| [`lakefile.toml`](lakefile.toml) | Build configuration and Mathlib version |
| [`.github/workflows`](.github/workflows) | CI, releases and dependency updates |

## Maintenance

* **API docs:** CI builds and publishes them to GitHub Pages once **Settings → Pages → Source** is
  set to "GitHub Actions". Until then, that step is skipped.
* **Dependency updates:** run the **Update Dependencies** workflow from the Actions tab. To let it
  open pull requests, turn on **Settings → Actions → General → Allow GitHub Actions to create and
  approve pull requests**.
