# LEAN-Lab

[![Lean Action CI](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/EricZzzz-sleep/LEAN-Lab/actions/workflows/lean_action_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.34.0--rc2-blue)](lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.34.0--rc2-blueviolet)](https://github.com/leanprover-community/mathlib4)

Open conjectures from the [OEIS](https://oeis.org), stated in Lean 4 on top of
[Mathlib](https://github.com/leanprover-community/mathlib4), and worked on one at a time.

Each problem lives in its own folder with both its Lean file(s) and a `ROADMAP.md`. Its Lean file
defines the sequence, checks the definition against the OEIS data with `#guard`, and states the
conjecture with `sorry`. Some files also include warm-up lemmas: known facts that are useful on
the way to the conjecture.

**Contents:** [Problems](#problems) · [Roadmap workflow](#roadmap-workflow) ·
[Getting started](#getting-started) · [Project layout](#project-layout) ·
[Adding a problem](#adding-a-problem)

## Problems

| | OEIS | Conjecture | Lean file | Roadmap | Status |
| :---: | --- | --- | --- | --- | --- |
| ▶️ | [A003415](https://oeis.org/A003415) | The arithmetic derivative has no nontrivial cycles (Ufnarovski–Åhlander) | [`ArithmeticDerivative.lean`](LeanLab/A003415/ArithmeticDerivative.lean) | [`ROADMAP.md`](LeanLab/A003415/ROADMAP.md) | 🚧 In progress |
| | [A088643](https://oeis.org/A088643) | Greedy prime-sum rows are permutations of `{1, …, n}` | [`PrimeSumRows.lean`](LeanLab/A088643/PrimeSumRows.lean) | [`ROADMAP.md`](LeanLab/A088643/ROADMAP.md) | 🧩 Reduced to the block lemma |
| | [A268642](https://oeis.org/A268642) | Seelmann's sequence is a permutation of the positive integers | [`Seelmann.lean`](LeanLab/A268642/Seelmann.lean) | [`ROADMAP.md`](LeanLab/A268642/ROADMAP.md) | ✅ **Proved** (0 `sorry`) |
| | [A006093](https://oeis.org/A006093) | Sums of `1/(p - 1)` over runs of consecutive primes are distinct (Z.-W. Sun) | [`PrimeReciprocalSums.lean`](LeanLab/A006093/PrimeReciprocalSums.lean) | [`ROADMAP.md`](LeanLab/A006093/ROADMAP.md) *(placeholder)* | Stated |
| | [A007504](https://oeis.org/A007504) | Every `n ≥ 5340` is `S(i) + S(j) + 2S(k)`, with `S(m)` the sum of the first `m` primes (Z.-W. Sun) | [`SumsOfPrimeSums.lean`](LeanLab/A007504/SumsOfPrimeSums.lean) | [`ROADMAP.md`](LeanLab/A007504/ROADMAP.md) *(placeholder)* | Stated |

▶️ marks the problem currently being worked on. **A268642 is completely proved (0 `sorry`);** the other four conjectures remain open.

### Current: A003415

See [`LeanLab/A003415/ROADMAP.md`](LeanLab/A003415/ROADMAP.md) for the proof roadmap (in Chinese:
common trunk `ReducedCycle`, four unified end-to-end attack roads A–D, two cross-cutting support
engines S1–S2, and Lean 4 sprint plan).
Pen-and-paper proofs and computational evidence are in
[`LeanLab/A003415/notes/`](LeanLab/A003415/notes/README.md) (in Chinese), with scripts in
[`LeanLab/A003415/scripts/`](LeanLab/A003415/scripts/).

| Result | Lean name | File | Status |
| --- | --- | --- | --- |
| `0' = 0`, `1' = 0`, `p' = 1`, `(mn)' = m'n + mn'`, `(p^p)' = p^p` | `arithDeriv_mul`, `arithDeriv_prime_pow_self` | [`ArithmeticDerivative.lean`](LeanLab/A003415/ArithmeticDerivative.lean) | ✅ |
| Fixed points are `0` and `p^p` | `arithDeriv_eq_self_iff` | [`ArithmeticDerivative.lean`](LeanLab/A003415/ArithmeticDerivative.lean) | ✅ |
| U–Å Thms 4–5, `rad`/`excess`/`Bfactor`, `logAd`, `ReducedCycle` (C0–C4), `∑ c_max(p)/p > 2` | `exists_reducedCycle_of_not_fixed`, `two_lt_sum_maxVal_div_prime` | [`Valuations.lean`](LeanLab/A003415/Valuations.lean) | ✅ |
| Road C No-Go Thms C.1, C.3, C.4 & C.5 (no stepwise prime-additive / `α(ω) + ∑ w(p, v_p)` potential on `ℛ` or even `ω ≤ 3`) | `no_prime_additive_lyapunov`, `no_bank_omega_lyapunov_omega_le_three` | [`NoGoPotentials.lean`](LeanLab/A003415/NoGoPotentials.lean) | ✅ |
| 2-cycles ⇔ Conjecture 4, `ω(nm) ≥ 59`, `277# ≤ nm`, `min(n,m) > 2.16×10^56` | `two_cycle_iff_conj4`, `two_cycle_omega_ge_59`, `two_cycle_min_gt` | [`TwoCycles.lean`](LeanLab/A003415/TwoCycles.lean) | ✅ |
| Squarefree `k`-cycles (`∑ 1/p > k/⌊k/2⌋`, `|S| ≥ 59`, `k=3 ⇒ |S| ≥ 336`), 2-cycle parity & semiprimes | `squarefree_support_card_ge_59`, `two_cycle_parity_bounds`, `two_cycle_semiprime_iff` | [`SquarefreeCycles.lean`](LeanLab/A003415/SquarefreeCycles.lean) | ✅ |
| 2-cycle mod-4 & mod-3 laws, semiprime Giuga congruence (`ω(n) ≥ 1412`, `n > 10^5040`), triprime bounds (`ω(n) ≥ 67`, odd `≥ 535`, `n > 10^1647`) | `two_cycle_mod_four`, `two_cycle_mod_three`, `two_cycle_semiprime_omega_and_size`, `two_cycle_triprime_bounds` | [`TwoCycleObstructions.lean`](LeanLab/A003415/TwoCycleObstructions.lean) | ✅ |
| Subderivatives `D_S`: complete trichotomy & no nontrivial cycles for `|S| = 1` (Emmons–Xiao) and `|S| = 2` | `subDeriv_singleton_trichotomy`, `subDeriv_pair_trichotomy`, `subDeriv_pair_no_nontrivial_cycles` | [`Subderivative.lean`](LeanLab/A003415/Subderivative.lean) | ✅ |
| Bridge B: no `ω ≤ 2` cycle (`max ω ≥ 3`) and no `|S| ≤ 4` cycle (`|S| ≥ 5`, pure pen-and-paper) | `exists_omega_ge_three`, `four_le_support_card`, `five_le_support_card` | [`SmallSupport.lean`](LeanLab/A003415/SmallSupport.lean) | ✅ |
| **No nontrivial cycles** (open) | `no_nontrivial_cycles` | [`ArithmeticDerivative.lean`](LeanLab/A003415/ArithmeticDerivative.lean) | ⬜ |

## Roadmap workflow

Every problem folder (`LeanLab/Axxxxxx/`) maintains its own `ROADMAP.md`:

- **Unstarted problems** keep a placeholder `ROADMAP.md` recording the target statement and a
  `Progress Log` section until active work begins.
- **Annotate on every update:** every commit or PR that adds proofs, lemmas, counterexample
  checks, or strategy changes to a problem **must** also update its `ROADMAP.md`—updating the
  milestone status and appending a dated note under `Progress Log` (what was proved, what
  failed/blocked, or how a track changed).

## Getting started

Install [elan](https://github.com/leanprover/elan), which picks up the Lean version pinned in
[`lean-toolchain`](lean-toolchain). Then:

```sh
git clone https://github.com/EricZzzz-sleep/LEAN-Lab.git
cd LEAN-Lab
lake exe cache get   # download prebuilt Mathlib
lake build
```

The build prints a ``declaration uses `sorry` `` warning for each statement that is not proved
yet. A failing `#guard` means a definition no longer matches the OEIS data.

## Project layout

```text
LeanLab.lean                        imports every problem
LeanLab/
├── A003415/
│   ├── ArithmeticDerivative.lean
│   ├── Valuations.lean         Layer 0 + Stage 2 ReducedCycle (C0–C4)
│   ├── NoGoPotentials.lean        Road C exact Farkas No-Go Thms C.1, C.3, C.4 & C.5
│   ├── TwoCycles.lean             2-cycles ⇔ Conjecture 4 & 10^56 lower bounds
│   ├── SquarefreeCycles.lean      L0.10 squarefree k-cycles + 2-cycle parity & semiprimes
│   ├── TwoCycleObstructions.lean  2-cycle mod-4/mod-3 laws, semiprime 10^5040 & triprime bounds
│   ├── Subderivative.lean         D_S & complete |S| = 1, 2 trichotomy
│   ├── SmallSupport.lean          Bridge B: no ω ≤ 2 cycle & no |S| ≤ 4 cycle (|S| ≥ 5)
│   ├── ROADMAP.md
│   ├── notes/                  pen-and-paper proofs and computations
│   └── scripts/                search and verification scripts
├── A088643/
│   ├── PrimeSumRows.lean
│   ├── BlockReduction.lean        row n = block ++ row (k - 1); closing blocks ⇒ conjecture
│   └── ROADMAP.md
├── A268642/
│   ├── Seelmann.lean
│   └── ROADMAP.md
├── A006093/
│   ├── PrimeReciprocalSums.lean
│   └── ROADMAP.md
└── A007504/
    ├── SumsOfPrimeSums.lean
    └── ROADMAP.md
```

Each file has its own namespace, such as `LeanLab.A003415`, so helper lemmas for one problem
never clash with another's. Longer proofs can be split into more files inside the same folder.

## Adding a problem

1. Create `LeanLab/Axxxxxx/Name.lean` with a module docstring that states the conjecture and
   links the OEIS entry.
2. Define the sequence. Prefer a computable definition, so `#guard` can check it against the
   OEIS data.
3. State the conjecture with `sorry`, and add warm-up lemmas if they help.
4. Create `LeanLab/Axxxxxx/ROADMAP.md` (a placeholder with a `Progress Log` section is fine until
   work begins).
5. Import the file in [`LeanLab.lean`](LeanLab.lean) and add a row (with both Lean file and
   `ROADMAP.md` links) to the table above.

The earlier MATH 147 lecture-note formalizations were removed from this repository; they are
still in the git history at commit
[`17b969d`](https://github.com/EricZzzz-sleep/LEAN-Lab/tree/17b969d).
