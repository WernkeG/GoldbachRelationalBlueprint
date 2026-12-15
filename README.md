# A Relational Induction Framework for the Strong Goldbach Conjecture (Lean 4 Blueprint)

**Author:** Gerhard Wernke (Bielefeld, Germany)  
**Preprint & Empirical Data (Zenodo):** [https://doi.org/10.5281/zenodo.23898696](https://doi.org/10.5281/zenodo.23898696)  
**Interactive Lean 4 Dependency Graph:** [View Live Blueprint Graph](https://github.com/WernkeG/GoldbachRelationalBlueprint/)

## Overview
This repository hosts the formal Lean 4 blueprint and
machine-verified core modules for the relational induction
framework on symmetric 6-arithmetic progressions ($n \to n+6$).

### Repository Structure
* **`GoldbachBlueprint/DiscreteCore.lean`**: Formally verified neutralization of prime sieves $2$ and $3$,
$T_6$ shift invariance, deterministic pair-inheritance across the 4
successful configurations, and base-case anchors up to $n = 158$ (0
`sorry`s).
* **`GoldbachBlueprint/AnalyticCore.lean`**: Formally verified Weyl exponential sums, Major Arc
phase-rotation laws ($e^{-12\pi i \alpha}$), and structural
inductive closure (0 `sorry`s).
* **`GoldbachBlueprint/SplineMonotonicity.lean`**: Formalization of adaptive primorial step sizes ($\Delta_i(n) =
g(n+6i) - g(n) > 0$) and open target theorems for automated
theorem provers and researchers.
* **`blueprint/`**: LaTeX source files generating the interactive dependency graph.
