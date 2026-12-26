# Conformal invariance of the critical three-dimensional long-range φ⁴ field

Xulei Sun, Yale University · xulei.sun@yale.edu

[Paper](main.pdf) · [LaTeX source](main.tex) · [Lean sources](lean/ConformalPhi4) · [Numerical checks](checks) · [Reference output](checks/reference)

Theorem 1.1 concerns a real scalar field of dimension Δ = (3 − ε)/4. For each smooth radial ultraviolet mollifier of integral one, and sufficiently small positive ε depending on that mollifier, it gives an open interval of quartic couplings and a critical mass function. The spatial cutoff is removed first. The smoothing length then tends to zero. The resulting non-Gaussian law is common to all admissible choices. Its point correlations are continuous at distinct points, locally integrable, and covariant under Möbius transformations with weight Δ.

The reference model and the Ward argument are in Sections 2–7. Section 8 compares smooth cutoffs. Sections 9–10 treat the spatial cutoff in the interaction, including the transition region. The parameters are collected in Section 11. Appendix A gives the one-step estimates and Appendix B lists the notation.

## Scope of the Lean results

The project uses Lean 4.33.0 and Mathlib v4.33.0. It contains 353 library modules and a single import file. The table uses names relative to the namespace `ConformalPhi4`. The numbers embedded in some identifiers are retained for compatibility. The paper numbers are in the first column.

| Paper | Lean declaration and source | Hypotheses and conclusion |
|---|---|---|
| Proposition 7.3 | [`mobius_covariance`](lean/ConformalPhi4/Covariance.lean) | In dimension at least two, continuity on configurations, translations, orthogonal symmetry, homogeneity and the weak special conformal Ward identity imply covariance at every configuration with finite images. The implication is independent of the field construction. |
| Theorem 10.4, existence and common weak limit | [`Flow.FC.theoremFLimitFamily_of_BMS`](lean/ConformalPhi4/TheoremFAssembly.lean) | The sole premise is [`BMS.BMSEstimates`](lean/ConformalPhi4/BMSEstimates.lean). For every mollifier there is a positive threshold. For each allowed ε the interval and mass function are chosen before the coupling and positive ultraviolet length. For each such choice there is one probability law on tempered distributions for all admissible infrared profiles and all divergent sequences of positive radii. Cutoff laws exist, and any such sequence converges weakly to this law. |
| Section 11, assembly of the infrared hypotheses | [`Flow.FC.theoremFDataFamily_of_BMS`](lean/ConformalPhi4/TheoremFAssembly.lean) | The same premise supplies the uniform choices and all input data for the infrared argument. The two target propositions are defined in [TheoremFPremises.lean](lean/ConformalPhi4/TheoremFPremises.lean). |
| Lemma 8.1 | [`Cov141.lemma_14_1_a`, `_b`, `_c0`, `_c2`, `_d0`, `_d2`](lean/ConformalPhi4/Cov141.lean), [`Cov141.lemma_14_1_b_pos`](lean/ConformalPhi4/Cov141Pos.lean) | Splitting, support, positivity and estimates under the displayed shell, smoothing and moment hypotheses. |
| Lemma 8.2, comparison bound | [`Flow.Dat.lemma_14_2_b`](lean/ConformalPhi4/Lemma142.lean) | Given odd L ≥ 180, the pointwise bound, coupled data satisfying the jet and regulator estimates, and the numerical smallness assumptions, bound the changes in the four coordinates by a constant times the input discrepancy. |
| Proposition 8.3 | [`BMS.lemma_14_3`](lean/ConformalPhi4/Lemma143.lean) | Uses L ≥ 65536, the initial quartic window, the strong and weak flow bounds, their compatible inclusion, a reference flow, a decaying comparison error and the parameter inequalities. Gives the tuned mass, uniqueness in the box and convergence to the reference trajectory. |
| Lemma 9.1 | [`Flow.Bulk.lemma_15_6`](lean/ConformalPhi4/Lemma156.lean) | Uniform activity estimate at the enhanced weight for odd L ≥ 180 given the background recursion, extraction radius greater than two, estimates and numerical smallness. |
| Proposition 9.2 | [`Flow.Bulk.prop_15_5`](lean/ConformalPhi4/Prop155.lean) | Partition function decomposition and local bounds under the flow estimates, compatible levels, initial weights, regularity and smallness assumptions. |
| Lemma 9.3, (9.5) | [`Flow.Bulk.lemma_15_7`, `Flow.Bulk.lemma_15_7_lim`](lean/ConformalPhi4/Lemma157.lean) | A bounded weighted insertion on a connected set, admissible regions and the ordinary and marked estimates give an error bounded by a constant times θ to the protected depth, and convergence as that depth diverges. |
| Lemma 3.3, even central row | [`Flow.Bulk.lemma_9_7_b`](lean/ConformalPhi4/Lemma97.lean), [`Flow.FC.lemma_9_7_b_sm`](lean/ConformalPhi4/Lemma97Sm.lean) | The polynomial decomposition and weighted remainder estimate use the even mark, centered anchor, affine probe and jet hypotheses of the declarations. The latter result specializes to smooth fields. |
| Proposition 6.1, finite identity (6.2) | [`Ward1.ward_cut`](lean/ConformalPhi4/WardCut3.lean), [`Ward1.DD_conf`](lean/ConformalPhi4/WardConf.lean) | The Gaussian identity uses a smooth stationary Gaussian field, a compactly supported vector field, a cutoff equal to one on its support, bounded supported source and cutoff, nonnegative cutoff and positive quartic coupling. The covariance reduction uses radiality and the conformal distance identity. |

The analytic premise comprises the local regulator, stability, kernel and Taylor bounds and the fluctuation, extraction and step estimates in Appendix A. The paper supplies their proofs. The full nine-derivative bounds in the paper restrict to the smooth fields and the lower-order directional estimates used by the formal induction. It also gives the identification of the limiting scalar in Lemma 9.3 with the infinite-volume covariance cutoff expectation, the ultraviolet limit, the other marked estimates and the derivation of the limiting Ward identity. The Lean file [Statement.lean](lean/ConformalPhi4/Statement.lean) contains definitions including a proposition specifying the full target. The proved implications above describe the scope of formal verification.

### Building and checking axioms

With the pinned toolchain available through Elan, run from the repository root on Linux.

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The manifest pins all dependencies. The first command inside the project obtains the Mathlib cache. The source paths linked in the table are relative to the repository root. [Axioms.lean](lean/Axioms.lean) prints the dependencies of 20 declarations. The [recorded output](lean/axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound` for each of them.

With prebuilt packages in `.lake/packages`, a clean build of the 353 modules and the import file took about 30 minutes with three single-threaded Lean processes, and the axiom audit 7 seconds.

The following equivalent build uses Python 3.11 and a fresh project output directory. Run it from `lean/` after making the prebuilt dependencies available.

```sh
python -I - <<'PY'
import concurrent.futures as cf
import graphlib
import os
from pathlib import Path
import re
import subprocess

out = Path(".lake/build/lib/lean")
(out / "ConformalPhi4").mkdir(parents=True, exist_ok=True)
deps = list(Path(".lake/packages").glob("*/.lake/build/lib/lean"))
os.environ["LEAN_PATH"] = os.pathsep.join(str(p.absolute()) for p in [out, *deps])
files = {p.stem: p for p in Path("ConformalPhi4").glob("*.lean")}
files["ConformalPhi4"] = Path("ConformalPhi4.lean")
order = graphlib.TopologicalSorter({
    k: set(re.findall(r"^import ConformalPhi4\.(\w+)", p.read_text(), re.M))
    for k, p in files.items()
})
order.prepare()

def build(k):
    p = files[k]
    subprocess.run(["lean", "-j1", "-DautoImplicit=false",
                    "-DrelaxedAutoImplicit=false", "-o",
                    str(out / p.with_suffix(".olean")), str(p)], check=True)

with cf.ThreadPoolExecutor(3) as pool:
    jobs = {}
    while order.is_active():
        for k in order.get_ready():
            jobs[pool.submit(build, k)] = k
        for task in cf.wait(jobs, return_when=cf.FIRST_COMPLETED).done:
            task.result()
            order.done(jobs.pop(task))
subprocess.run(["lean", "-j2", "Axioms.lean"], check=True)
PY
```

## Numerical checks

The programs use fixed inputs and seeds. They check algebra, scaling factors, finite identities and example inequalities. Their outputs do not certify the analytic estimates. In particular, `constant_bounds.py` uses illustrative upper bounds unless given a JSON file with `--bounds`.

| Program | Calculation |
|---|---|
| [wick_coefficients.py](checks/wick_coefficients.py) | Wick subtraction, local projection coefficients and the quadratic recursion |
| [fixed_point_coefficient.py](checks/fixed_point_coefficient.py) | Integrated covariance identity in (2.3) |
| [shell_integrals.py](checks/shell_integrals.py) | Radial shell integrals and normalization factors |
| [power_counting.py](checks/power_counting.py) | Exact rational inequalities for contours and Taylor powers |
| [geometry_and_stability.py](checks/geometry_and_stability.py) | Size change under reblocking and the powers in the regulator |
| [extraction_formula.py](checks/extraction_formula.py) | Connected extraction with the singleton included and deliberately omitted |
| [polymer_identities.py](checks/polymer_identities.py) | Regrouping in the presence of holes, two marks and a bulk derivative |
| [ward_identity.py](checks/ward_identity.py) | Zero-dimensional and one-dimensional checks of the finite Ward formula |
| [covariance_comparison.py](checks/covariance_comparison.py) | Signed mollifier, support, positivity and quadratic convergence |
| [stopping_levels.py](checks/stopping_levels.py) | One-dimensional stopping geometry, counting and a Fourier residual estimate |
| [constant_bounds.py](checks/constant_bounds.py) | Selection of constants in Section 11 in logarithmic coordinates |

The recorded environment was Linux x86-64 with CPython 3.11.11, NumPy 2.3.5, SciPy 1.17.1, SymPy 1.14.0 and mpmath 1.3.0. From the repository root, with these packages installed in a virtual environment, run

```sh
export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
results=$(mktemp -d)
for file in checks/*.py
do
    python -I "$file" > "$results/$(basename "$file" .py).txt" || exit 1
done
diff -r checks/reference "$results"
```

The run takes about one minute on one core and reproduces the eleven reference files byte for byte. Floating-point output may differ across platforms. In the extraction check the rows omitting singletons are negative controls.

## Paper and licenses

Run `pdflatex -halt-on-error main.tex` three times with TeX Live 2024. The bibliography is included in the source.

Copyright 2026 Xulei Sun. The [paper and its source](LICENSE-paper.md) are licensed under CC BY 4.0. The [Apache License 2.0](LICENSE) covers the rest of the repository.
