/- The one-step recursion for the couplings and the activity. -/
import ConformalPhi4.PairQ
import ConformalPhi4.PairStep

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

-- Wick covariances before and after the step.
structure Cov where
  C : E3 → ℝ
  Cp : E3 → ℝ

-- Coordinates entering the renormalization map.
structure Ust (𝔽 : Type*) where
  g : ℝ
  μ : ℝ
  w1 : E3 → ℝ
  w2 : E3 → ℝ
  w3 : E3 → ℝ
  R : Finset Blk → 𝔽 → ℝ

-- Centroid of a polymer.
noncomputable def bar (X : Finset Blk) (ν : Fin 3) : ℝ := (∑ x ∈ X, (x.pos ν : ℝ)) / X.card

-- Constant and centered linear directions for local extraction.
structure Crd {F : Fld 𝔽 L} (E : FSp F) where
  one : 𝔽
  xc : Finset Blk → Fin 3 → 𝔽
  one_ev : ∀ y, E.ev y one = 1
  xc_ev : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ x ∈ X, ∀ y ∈ cb x, ∀ ν, E.ev y (xc X ν) = y ν - bar X ν
  one_le : ∀ x : Blk, x.lev = 0 → F.p x one ≤ 1 / 2
  xc_le : ∀ X, IsPoly L 0 X → X.card ≤ 8 → ∀ x ∈ X, ∀ ν, F.p x (xc X ν) ≤ 1 / 2

namespace FSp

variable {F : Fld 𝔽 L} (E : FSp F) (T : Crd E)

-- Difference of powers of the scaled and next covariances.
noncomputable def vp (D : Cov) (p : ℕ) (x : E3) : ℝ :=
  ((L : ℝ) ^ (2 * E.dφ) * D.C ((L : ℝ) • x)) ^ p - D.Cp x ^ p

-- Variance for the averaged potential.
noncomputable def ct (D : Cov) : ℝ := (L : ℝ) ^ (-(2 * E.dφ)) * D.Cp 0

-- Rescaled quartic coupling.
noncomputable def gL (U : Ust 𝔽) : ℝ := (L : ℝ) ^ (3 - 4 * E.dφ) * U.g

-- Averaged remainder on the original polymer.
noncomputable def Rsh {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽) (U : Ust 𝔽) (X : Finset Blk)
    (φ : 𝔽) : ℝ := ∫ ω, U.R X (ζ ω + φ) ∂P

section alpha

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽) (U : Ust 𝔽) (D : Cov) (X : Finset Blk)

-- Directional derivative of the averaged remainder at zero.
noncomputable def rj (f : 𝔽) (m : ℕ) : ℝ := (iteratedDeriv m (Fld.ln (Rsh P ζ U X) 0 f) 0).re

-- Value of the averaged potential at zero.
noncomputable def V0 : ℝ := X.card * (3 * U.g * E.ct D ^ 2 - U.μ * E.ct D)
-- Second derivative in the constant direction.
noncomputable def V2 : ℝ := 2 * X.card * (U.μ - 6 * U.g * E.ct D)
-- Fourth derivative in the constant direction.
noncomputable def V4 : ℝ := 24 * X.card * U.g

variable {E}

-- Constant extraction coefficient.
noncomputable def al0 : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * rj P ζ U X T.one 0

-- Quadratic extraction coefficient.
noncomputable def al2 : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * (1 / 2) *
  (rj P ζ U X T.one 2 + rj P ζ U X T.one 0 * E.V2 U D X)

-- Quartic extraction coefficient.
noncomputable def al4 : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * (1 / 24) *
  (rj P ζ U X T.one 4 + 6 * rj P ζ U X T.one 2 * E.V2 U D X + rj P ζ U X T.one 0 * V4 U X +
    3 * rj P ζ U X T.one 0 * E.V2 U D X ^ 2)

-- Mixed derivative tested with the centered coordinate.
noncomputable def al1 (ν : Fin 3) : ℝ := Real.exp (E.V0 U D X) * (X.card : ℝ)⁻¹ * (1 / 2) *
  (rj P ζ U X (T.one + T.xc X ν) 2 - rj P ζ U X T.one 2 - rj P ζ U X (T.xc X ν) 2)

end alpha

-- Small polymers with a specified coarse cover.
noncomputable def clos (L : ℕ) (W : Finset Blk) : Finset (Finset Blk) :=
  (kids L W).powerset.filter fun X => IsPoly L 0 X ∧ X.card ≤ 8 ∧ X.image (up (L := L)) = W

section step

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ζ : Ω → 𝔽) (U : Ust 𝔽) (D : Cov)

variable {E}

-- Coefficients of the local subtraction from the remainder.
noncomputable def aR (W : Finset Blk) (x : Blk) (i : Fin 6) : ℝ :=
  ∑ X ∈ (clos L W).filter (fun X => x ∈ X),
    ![al4 T P ζ U D X, al2 T P ζ U D X, al1 T P ζ U D X 0, al1 T P ζ U D X 1, al1 T P ζ U D X 2, al0 T P ζ U D X] i

variable (E)

-- Integral of a covariance difference over a section of a pair domain.
noncomputable def csec (p : ℕ) (W : Finset Blk) (x : E3) : ℝ := ∫ y in {y | (x, y) ∈ tX W}, E.vp D p (x - y)

-- Coefficients from the second-order Wick contractions.
noncomputable def aQ (W : Finset Blk) (x : E3) : Fin 6 → ℝ :=
  ![36 * E.gL U ^ 2 * E.csec D 2 W x,
    48 * E.gL U ^ 2 * E.csec D 3 W x - 6 * D.Cp 0 * (36 * E.gL U ^ 2 * E.csec D 2 W x), 0, 0, 0,
    3 * D.Cp 0 ^ 2 * (36 * E.gL U ^ 2 * E.csec D 2 W x) - D.Cp 0 * (48 * E.gL U ^ 2 * E.csec D 3 W x) +
      12 * E.gL U ^ 2 * E.csec D 4 W x]

variable {E}

-- Scalar part of the local subtraction.
noncomputable def F0 (W : Finset Blk) (l : Blk) : ℝ :=
  12 * E.gL U ^ 2 * (∫ x in cb l, E.csec D 4 W x) +
    ∑ X ∈ clos L W, ∑ _x ∈ X.filter (fun x => up (L := L) x = l),
      (al0 T P ζ U D X + E.ct D * al2 T P ζ U D X + 3 * E.ct D ^ 2 * al4 T P ζ U D X)

-- Total vacuum coefficient on a coarse block.
noncomputable def E0 (l : Blk) : ℝ := if l.lev = 1 then ∑ W ∈ sm L l, F0 T P ζ U D W l else 0

-- Sum of local terms removed in extraction.
noncomputable def Fx (W : Finset Blk) (l : Blk) (φ : 𝔽) : ℝ :=
  if l.lev = 1 then E.Fl l (E.aQ U D W) (aR T P ζ U D W) φ else 0

variable (E)

-- Input activity with quadratic part and remainder.
noncomputable def Kf (X : Finset Blk) (φ : 𝔽) : ℝ :=
  E.QV 0 X ⟨D.C, U.w1, U.w2, U.w3⟩ U.g U.μ φ + U.R X φ

variable {E}

-- Full activity after integrating and extracting.
noncomputable def Kn : Finset Blk → 𝔽 → ℝ :=
  nextK L P ζ (fun x => E.loc x (cV U.g U.μ (D.C 0))) (fun x => E.loc x (cV U.g U.μ (E.ct D)))
    (Fx T P ζ U D) (E0 T P ζ U D) (E.Kf U D)

-- Reference unit cube at the origin.
def Δ₀ : Blk := ⟨0, 0⟩

-- Sum of quartic coefficients including rescaling.
noncomputable def A4 : ℝ := (L : ℝ) ^ (3 - 4 * E.dφ) * ∑ X ∈ sm L Δ₀, al4 T P ζ U D X
-- Sum of quadratic coefficients including rescaling.
noncomputable def A2 : ℝ := (L : ℝ) ^ (3 - 2 * E.dφ) * ∑ X ∈ sm L Δ₀, al2 T P ζ U D X

-- Updated quartic coordinate.
noncomputable def gn : ℝ := E.gL U - 36 * (∫ x, E.vp D 2 x) * E.gL U ^ 2 - A4 T P ζ U D

-- Updated mass coordinate.
noncomputable def μn : ℝ := (L : ℝ) ^ (3 - 2 * E.dφ) * U.μ - 48 * (∫ x, E.vp D 3 x) * E.gL U ^ 2 -
  A2 T P ζ U D - 6 * D.Cp 0 * A4 T P ζ U D

variable (E)

-- Kernel recursion combining dilation and the new increment.
noncomputable def cwn : CW where
  C := D.Cp
  w1 := fun x => E.vp D 1 x + (L : ℝ) ^ (2 * E.dφ) * U.w1 ((L : ℝ) • x)
  w2 := fun x => E.vp D 2 x + (L : ℝ) ^ (4 * E.dφ) * U.w2 ((L : ℝ) • x)
  w3 := fun x => E.vp D 3 x + (L : ℝ) ^ (6 * E.dφ) * U.w3 ((L : ℝ) • x)

variable {E}

-- Updated remainder after removing the new quadratic part.
noncomputable def Rn (Z : Finset Blk) (φ : 𝔽) : ℝ :=
  Kn T P ζ U D Z φ - E.QV 1 Z (E.cwn U D) (gn T P ζ U D) (μn T P ζ U D) φ

end step

end FSp

end

end Flow

end ConformalPhi4
