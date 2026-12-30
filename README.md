# Conformal invariance of the critical three-dimensional long-range φ⁴ field

Xulei Sun, Yale University · xulei.sun@yale.edu  
Yang Chen, Shanghai Jiao Tong University

[Paper, version 3](main.pdf) · [LaTeX](main.tex) · [Lean](lean/ConformalPhi4) · [Numerical checks](checks) · [Reference outputs](checks/reference)

For each smooth radial mollifier of integral one and sufficiently small positive ε, Theorem 1.1 gives an open interval of quartic couplings and a critical mass function. Removing the spatial cutoff first and then the smoothing gives a common non-Gaussian field of dimension Δ = (3 − ε)/4. Its moments determine its law, and its point correlations are continuous at distinct points and transform covariantly under Möbius maps. Corollary 1.2 rules out finite-order Wiener chaos representations.

## Paper and Lean declarations

The main result is [`ConformalPhi4.main : ConformalPhi4.MainStatement`](lean/ConformalPhi4/MainTheorem.lean). Its proof has no hypotheses. Names below are relative to `ConformalPhi4`.

[`BMS.bmsEstimatesOrder`](lean/ConformalPhi4/BMS/Estimates.lean) proves the [one-step estimates](lean/ConformalPhi4/UV/Order.lean) for every jet order `n ≥ 9`. The reference flow uses order nine. The ultraviolet comparison uses order ten to retain nine derivatives after varying the field argument. The [order-nine equivalence](lean/ConformalPhi4/UV/Nine.lean) gives `BMS.bmsEstimates : BMS.BMSEstimates`.

For the remainder estimate, the Lean proof compares two complex-parameter families, one with the incoming remainder set to zero. It identifies the [quadratic Wick term](lean/ConformalPhi4/BMS/Quadratic.lean) in that family and the [cubic term](lean/ConformalPhi4/BMS/Cubic.lean) in the difference. [Schwarz estimates](lean/ConformalPhi4/BMS/Combination.lean) on [four disks](lean/ConformalPhi4/BMS/Contours.lean) then give the powers of the coupling in the two field norms.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 | [`mainWithBounds`, `main`](lean/ConformalPhi4/MainTheorem.lean), [`MainStatement`](lean/ConformalPhi4/Statement.lean) | A common law and correlations chosen before the mollifier; iterated weak limits, symmetries, non-Gaussianity, the Schwartz moment formula, determinacy and global conformal covariance. `mainWithBounds` includes arbitrary positive cutoff sequences, local integrability, the nearest-neighbor bound and exponential moments for this law. |
| Appendix A | [`BMS.bmsEstimatesOrder9`, `BMS.bmsEstimatesOrder10`](lean/ConformalPhi4/BMS/Estimates.lean) | [Local estimates](lean/ConformalPhi4/BMS/Local.lean), [fluctuation integration](lean/ConformalPhi4/BMS/Fluctuation.lean), [extraction](lean/ConformalPhi4/BMS/Extraction.lean), [stability](lean/ConformalPhi4/BMS/Stability.lean), [coefficients](lean/ConformalPhi4/BMS/Coefficients.lean), [remainders](lean/ConformalPhi4/BMS/Remainder.lean), [regularity](lean/ConformalPhi4/BMS/Regularity.lean) and [analyticity](lean/ConformalPhi4/BMS/Analytic.lean). |
| §§6–7 | [`Flow.FC.theoremDWardFamily`, `Flow.FC.theoremDPointFamily`](lean/ConformalPhi4/BMS/Results.lean), [`Flow.FC.pointCases`](lean/ConformalPhi4/TheoremDPoint.lean), [`Limit.WardCase.schwartz`](lean/ConformalPhi4/Point/Family.lean) | Reference Ward identities, point correlations, nearest-neighbor bound and exponential moments. |
| §§8–11 | [`Flow.FC.theoremUVFamily`](lean/ConformalPhi4/BMS/Results.lean), [`Flow.FC.UV.Common.normalizedPoints`](lean/ConformalPhi4/BMS/Normalized.lean) | [Arbitrary positive real sequences](lean/ConformalPhi4/UV/Statement.lean) in the two successive limits; transfer of the point estimates to the normalized law. |
| Theorem 10.4, §11 | [`Flow.FC.theoremFLimitFamily`, `Flow.FC.theoremFDataFamily`](lean/ConformalPhi4/BMS/Results.lean) | Spatial cutoff removal and its input data from order nine. |
| Lemma 3.3 | [`Flow.Bulk.lemma_9_7_b`](lean/ConformalPhi4/Lemma97.lean), [`Flow.FC.lemma_9_7_b_sm`](lean/ConformalPhi4/Lemma97Sm.lean) | Even central Taylor estimate and its smooth-field version. |
| Proposition 6.1 | [`Ward1.ward_cut`](lean/ConformalPhi4/WardCut3.lean), [`Ward1.DD_conf`](lean/ConformalPhi4/WardConf.lean) | Finite Gaussian identity and covariance reduction. |
| Proposition 7.3 | [`mobius_covariance`](lean/ConformalPhi4/Covariance.lean) | From the weak Ward identity and similarity symmetries to finite transformations. |
| Lemmas 8.1–8.2 | [`Cov141.lemma_14_1_a`, `_b`, `_c0`, `_c2`, `_d0`, `_d2`](lean/ConformalPhi4/Cov141.lean), [`Cov141.lemma_14_1_b_pos`](lean/ConformalPhi4/Cov141Pos.lean), [`Flow.Dat.lemma_14_2_b`](lean/ConformalPhi4/Lemma142.lean) | Shell estimates and the comparison bound for coupled data. |
| Proposition 8.3 | [`BMS.lemma_14_3`](lean/ConformalPhi4/Lemma143.lean) | Mass tuning and convergence given the flow and comparison bounds. |
| Lemmas 9.1, 9.3 and Proposition 9.2 | [`Flow.Bulk.lemma_15_6`](lean/ConformalPhi4/Lemma156.lean), [`Flow.Bulk.prop_15_5`](lean/ConformalPhi4/Prop155.lean), [`Flow.Bulk.lemma_15_7`, `Flow.Bulk.lemma_15_7_lim`](lean/ConformalPhi4/Lemma157.lean) | Enhanced weights, variable integration depths and the error bound (9.5). |

The proof of Corollary 1.2 and the quantitative rate in Lemma 8.2 are in the paper. The formal ultraviolet limit uses qualitative convergence of the comparison errors.

## Build and audit

Use Elan with Lean 4.33.0 and the pinned Mathlib v4.33.0. From a fresh checkout, run:

```sh
cd lean
lake exe cache get
lake build
lake env lean -j1 Axioms.lean
```

To reproduce the timed build, start with a fresh copy of `lean/` and precompiled dependencies matching `lake-manifest.json`. Place or link the dependency directory at `.lake/packages`, leaving `.lake/build` absent. From that copy, run the following with Python 3.9 or later:

```sh
python3 build.py -j 4
lake env lean -j1 Axioms.lean
```

[build.py](lean/build.py) compiles every project module in dependency order with at most four concurrent `lean -j1` processes. [Axioms.lean](lean/Axioms.lean) checks the transitive axioms of every project declaration, including private and generated declarations. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. The [recorded audit](lean/axioms.txt) includes individual reports for the results cited above.

On Linux with four cores and a 54 GB memory allocation, the clean build of this release took **2 h 17 min 59 s** (1,837 modules including the import file). The audit took **15.26 s** and checked **35,491 declarations**, including 25,355 theorems. It found **zero violations** and printed 51 individual axiom reports.

For the paper, run `pdflatex -halt-on-error main.tex` three times from the repository root with TeX Live 2024. The numerical checks use Python 3.11, NumPy, SciPy, SymPy and mpmath.

Paper copyright © 2026 Xulei Sun and Yang Chen. [CC BY 4.0](LICENSE-paper.md).
