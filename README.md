# Conformal invariance of the critical three-dimensional long-range φ⁴ field

Xulei Sun, Yale University · xulei.sun@yale.edu

[Paper, version 2](main.pdf) · [LaTeX](main.tex) · [Lean](lean/ConformalPhi4) · [Numerical checks](checks) · [Reference outputs](checks/reference)

For each smooth radial mollifier of integral one and sufficiently small positive ε, Theorem 1.1 gives an open interval of quartic couplings and a critical mass function. Removing the spatial cutoff first and then the smoothing gives a common non-Gaussian field of dimension Δ = (3 − ε)/4. Its moments determine its law, and its point correlations are continuous at distinct points and transform covariantly under Möbius maps. Corollary 1.2 rules out finite-order Wiener chaos representations.

## Paper and Lean declarations

Names are relative to `ConformalPhi4`. The two premises of [`main`](lean/ConformalPhi4/MainTheorem.lean) are [`BMS.BMSEstimatesOrder 9` and `BMS.BMSEstimatesOrder 10`](lean/ConformalPhi4/UV/Order.lean). Appendix A gives their written proofs. [The order-nine equivalence](lean/ConformalPhi4/UV/Nine.lean) identifies the first premise with `BMS.BMSEstimates`.

| Paper | Lean declaration | Scope |
|---|---|---|
| Theorem 1.1 | [`main`](lean/ConformalPhi4/MainTheorem.lean) → [`MainStatement`](lean/ConformalPhi4/Statement.lean) | Common law and correlations chosen before the mollifier; iterated weak limits for all real L > 1 and integer powers of L; symmetries, a non-Gaussian marginal, the Schwartz moment formula, determinacy and global conformal covariance. |
| §§6–7 | [`Flow.FC.theoremDWardFamily_of_BMS`](lean/ConformalPhi4/TheoremDWard.lean), [`Flow.FC.theoremDPointFamily_of_BMS`, `Flow.FC.pointCases`](lean/ConformalPhi4/TheoremDPoint.lean), [`Limit.WardCase.schwartz`](lean/ConformalPhi4/Point/Family.lean) | Reference Ward identities, point correlations, nearest-neighbor bound and exponential moments. |
| §§8–11 | [`Flow.FC.theoremUVFamily_of_BMS`](lean/ConformalPhi4/UV/Marked/Result.lean), [`Flow.FC.main_of_parts`](lean/ConformalPhi4/UV/Main.lean) | [Arbitrary positive real sequences](lean/ConformalPhi4/UV/Statement.lean) in the two successive limits; assembly using the same reference law. |
| Theorem 10.4, §11 | [`Flow.FC.theoremFLimitFamily_of_BMS`, `Flow.FC.theoremFDataFamily_of_BMS`](lean/ConformalPhi4/TheoremFAssembly.lean) | Spatial cutoff removal and its input data from order nine. |
| Lemma 3.3 | [`Flow.Bulk.lemma_9_7_b`](lean/ConformalPhi4/Lemma97.lean), [`Flow.FC.lemma_9_7_b_sm`](lean/ConformalPhi4/Lemma97Sm.lean) | Even central Taylor estimate and its smooth-field version. |
| Proposition 6.1 | [`Ward1.ward_cut`](lean/ConformalPhi4/WardCut3.lean), [`Ward1.DD_conf`](lean/ConformalPhi4/WardConf.lean) | Finite Gaussian identity and covariance reduction. |
| Proposition 7.3 | [`mobius_covariance`](lean/ConformalPhi4/Covariance.lean) | From the weak Ward identity and similarity symmetries to finite transformations. |
| Lemmas 8.1–8.2 | [`Cov141.lemma_14_1_a`, `_b`, `_c0`, `_c2`, `_d0`, `_d2`](lean/ConformalPhi4/Cov141.lean), [`Cov141.lemma_14_1_b_pos`](lean/ConformalPhi4/Cov141Pos.lean), [`Flow.Dat.lemma_14_2_b`](lean/ConformalPhi4/Lemma142.lean) | Shell estimates and the comparison bound for coupled data. |
| Proposition 8.3 | [`BMS.lemma_14_3`](lean/ConformalPhi4/Lemma143.lean) | Mass tuning and convergence given the flow and comparison bounds. |
| Lemmas 9.1, 9.3 and Proposition 9.2 | [`Flow.Bulk.lemma_15_6`](lean/ConformalPhi4/Lemma156.lean), [`Flow.Bulk.prop_15_5`](lean/ConformalPhi4/Prop155.lean), [`Flow.Bulk.lemma_15_7`, `Flow.Bulk.lemma_15_7_lim`](lean/ConformalPhi4/Lemma157.lean) | Enhanced weights, variable integration depths and the error bound (9.5). |

## Build and audit

Use Elan with Lean 4.33.0 and the pinned Mathlib v4.33.0. From the repository root:

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

[Axioms.lean](lean/Axioms.lean) checks the transitive axioms of every project declaration, including private and generated declarations. The [recorded audit](lean/axioms.txt) covers 32,894 declarations (23,494 theorems) and gives individual reports for 28 results. All dependencies lie in `propext`, `Classical.choice` and `Quot.sound`.

With precompiled dependencies, a clean build of 1,745 library modules and the import file took **2 h 11 min 36 s** on Linux with three concurrent `lean -j1` processes and 24 GB of memory. The audit took **5.9 s**.

For the paper, run `pdflatex -halt-on-error main.tex` three times from the repository root with TeX Live 2024. The numerical checks use Python 3.11, NumPy, SciPy, SymPy and mpmath.
