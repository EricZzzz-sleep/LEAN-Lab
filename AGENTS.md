# Agent instructions

## Theorem names

These rules apply to every theorem in this repository.

* Name each theorem by a short form of its formal name, e.g. `bolzano_weierstrass`,
  `heine_cantor`, `mvt` (Mean Value Theorem), `cauchy_mvt`. If a result has no standard name,
  use a short description of what it says, e.g. `isLUB_unique`.
* Do not use numbers from the notes or a textbook (such as "Theorem 2.1" or `theorem_2_1`),
  whether in Lean names, docstrings, comments or the README.
* Start each docstring with the formal name in bold, then the statement, e.g.
  `/-- **Heine–Cantor**: if $f$ is continuous on $[a, b]$, then ... -/`.
* When referring to another result, use its name, not a number.
