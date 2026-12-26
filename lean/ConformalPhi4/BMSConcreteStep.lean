/- Concrete step in the renormalization group. See `potential_restrictSmooth`. -/
import ConformalPhi4.BMSActivity
import ConformalPhi4.BMSScale
import ConformalPhi4.OneStep

open Finset MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate ContDiff

namespace ConformalPhi4.BMS

open Flow Tiling Extraction Reblock
open Classical

variable {Ω : Type*} [MeasurableSpace Ω]

-- Average the regrouped products over a finite family of blocks.
noncomputable def fluctStep (L : ℕ) (P : Measure Ω) (Λ : Finset Blk)
    (v : Blk → ℂ) (K : Finset Blk → Ω → ℂ) (p : Blk → Ω → ℂ)
    (Z : Finset Blk) : ℂ :=
  𝒮 (up (L := L)) (Tch L) (Tch L) Λ (fun a : Ω → ℂ => ∫ sample, a sample ∂P) v K p Z

-- Product of fine weights in one coarse block.
noncomputable def blockedWeight (L : ℕ) (Λ : Finset Blk) (v : Blk → ℂ) (l : Blk) : ℂ :=
  Extraction.wt v (Λ.filter fun x => up (L := L) x = l)

-- Local subtraction with the vacuum factor removed.
noncomputable def extractStep (L : ℕ) (A : Finset Blk) (v : Blk → ℂ)
    (S : Finset Blk → ℂ) (F : Finset Blk → Blk → ℂ) (E₀ : Blk → ℂ) (Z : Finset Blk) : ℂ :=
  (∏ l ∈ Z, Complex.exp (E₀ l))⁻¹ *
    extr (Tch L) A v S (fun W l => Complex.exp (F W l)) (fun W l => Complex.exp (-F W l))
      (SmA L A) Z

-- Update of a complex activity in finite volume.
noncomputable def finiteStep (L : ℕ) (P : Measure Ω) (A : Finset Blk)
    (v : Blk → ℂ) (K : Finset Blk → Ω → ℂ) (p : Blk → Ω → ℂ)
    (F : Finset Blk → Blk → ℂ) (E₀ : Blk → ℂ) (Z : Finset Blk) : ℂ :=
  let Λ := kids L A
  (∏ l ∈ Z, Complex.exp (E₀ l))⁻¹ *
    extr (Tch L) (Λ.image (up (L := L))) (blockedWeight L Λ v)
      (fluctStep L P Λ v K p) (fun W l => Complex.exp (F W l))
      (fun W l => Complex.exp (-F W l)) (SmA L A) Z

theorem fluctStep_ofReal (L : ℕ) (P : Measure Ω) (Λ : Finset Blk)
    (v : Blk → ℝ) (K : Finset Blk → Ω → ℝ) (p : Blk → Ω → ℝ) (Z : Finset Blk) :
    fluctStep L P Λ (fun l => (v l : ℂ)) (fun X sample => (K X sample : ℂ))
      (fun l sample => (p l sample : ℂ)) Z =
      ((𝒮 (up (L := L)) (Tch L) (Tch L) Λ (fun a : Ω → ℝ => (∫ sample, a sample ∂P : ℝ))
        v K p Z : ℝ) : ℂ) := by
  unfold fluctStep 𝒮 Extraction.act
  push_cast
  refine sum_congr rfl fun C _ => ?_
  unfold wgt
  split_ifs
  · simp only [Extraction.wt, Pi.mul_apply, Finset.prod_apply]
    rw [← Complex.ofReal_prod]
    push_cast
    congr 1
    simpa only [Complex.ofReal_mul, Complex.ofReal_prod] using
      (integral_complex_ofReal (μ := P) (f := fun sample =>
        (∏ X ∈ C.toLeft, K X sample) * ∏ l ∈ C.toRight, p l sample))
  · simp

theorem finiteStep_ofReal (L : ℕ) (P : Measure Ω) (A : Finset Blk)
    (v : Blk → ℝ) (K : Finset Blk → Ω → ℝ) (p : Blk → Ω → ℝ)
    (F : Finset Blk → Blk → ℝ) (E₀ : Blk → ℝ) (Z : Finset Blk) :
    finiteStep L P A (fun l => (v l : ℂ)) (fun X sample => (K X sample : ℂ))
      (fun l sample => (p l sample : ℂ)) (fun W l => (F W l : ℂ)) (fun l => (E₀ l : ℂ)) Z =
      (((∏ l ∈ Z, Real.exp (E₀ l))⁻¹ *
        Step.K₂ (Tch L) (up (L := L)) (kids L A) (SmA L A)
          (fun a : Ω → ℝ => ∫ sample, a sample ∂P) v K p
          (fun W l => Real.exp (F W l)) (fun W l => Real.exp (-F W l)) Z : ℝ) : ℂ) := by
  unfold finiteStep Step.K₂
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_neg]
  simp only [extr, Extraction.act, term, newW, Kt, Jp, blockedWeight, Step.vL, Extraction.wt,
    fluctStep_ofReal, apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_prod, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_sub]

section RealStep

variable {𝔽 : Type*} [AddCommGroup 𝔽]

open Step

theorem finiteStep_nextK (L : ℕ) (P : Measure Ω) (ζ : Ω → 𝔽)
    (V Vt : Blk → 𝔽 → ℝ) (F : Finset Blk → Blk → 𝔽 → ℝ) (E₀ : Blk → ℝ)
    (K : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) :
    finiteStep L P (nb Z) (fun l => (Real.exp (-Vt l φ) : ℂ))
      (fun X sample => (K X (ζ sample + φ) : ℂ)) (fun l sample => (Pfun V Vt (ζ sample) l φ : ℂ))
      (fun W l => (F W l φ : ℂ)) (fun l => (E₀ l : ℂ)) Z =
        (nextK L P ζ V Vt F E₀ K Z φ : ℂ) :=
  finiteStep_ofReal _ _ _ _ _ _ _ _ _

variable [Module ℝ 𝔽] [MeasurableSpace 𝔽]

theorem finiteStep_bulk_next {L : ℕ} {F : Fld 𝔽 L} (B : Bulk F) (i : ℕ) (A : Finset Blk)
    (K : Finset Blk → 𝔽 → ℝ) (Z : Finset Blk) (φ : 𝔽) :
    finiteStep L (B.N i).P A (fun l => (vS (kids L A) B.Vt B.V φ l : ℂ))
      (fun X sample => (KS (B.N i) ((kids L A).biUnion (B.N i).nr) K φ X sample : ℂ))
      (fun l sample => (PS (B.N i) ((kids L A).biUnion (B.N i).nr) (kids L A) B.V B.Vt φ l sample : ℂ))
      (fun W l => (B.Fn W l φ : ℂ)) (fun l => (B.E0 l : ℂ)) Z =
        (B.next i A K Z φ : ℂ) :=
  finiteStep_ofReal _ _ _ _ _ _ _ _ _

end RealStep

-- Local coefficients obtained by differentiating the averaged remainder.
noncomputable def remainderCoefficients (n : ℕ) (g μ : ℂ) (ct : ℝ)
    (r₀ r₂ r₄ : ℂ) (mixed : Fin 3 → ℂ) : Fin 6 → ℂ :=
  let V₀ := (n : ℂ) * (3 * g * (ct : ℂ) ^ 2 - μ * ct)
  let V₂ := 2 * (n : ℂ) * (μ - 6 * g * ct)
  let V₄ := 24 * (n : ℂ) * g
  let prefactor := Complex.exp V₀ / (n : ℂ)
  ![prefactor / 24 * (r₄ + 6 * r₂ * V₂ + r₀ * V₄ + 3 * r₀ * V₂ ^ 2),
    prefactor / 2 * (r₂ + r₀ * V₂),
    prefactor * mixed 0, prefactor * mixed 1, prefactor * mixed 2, prefactor * r₀]

-- Constant after conversion to Wick powers.
def wickConstant (c : ℝ) (a : Fin 6 → ℂ) : ℂ :=
  a 5 + (c : ℂ) * a 1 + 3 * (c : ℂ) ^ 2 * a 0

theorem wick_decomposition (c : ℝ) (a : Fin 6 → ℂ) (t : ℂ) :
    a 0 * t ^ 4 + a 1 * t ^ 2 + a 5 =
      wickConstant c a + a 0 * (t ^ 4 - 6 * (c : ℂ) * t ^ 2 + 3 * (c : ℂ) ^ 2) +
        (a 1 + 6 * (c : ℂ) * a 0) * (t ^ 2 - (c : ℂ)) := by
  unfold wickConstant
  ring

section ExtractionData

open FC

variable {σ : ℕ} {hσ : 2 ≤ σ}

-- Fluctuation average of the remainder.
noncomputable def averagedR (P : Measure Ω) {X : Finset Blk} (ζ : Ω → Field σ hσ X)
    (R : Field σ hσ X → ℂ) (φ : Field σ hσ X) : ℂ :=
  ∫ sample, R (ζ sample + φ) ∂P

-- Taylor coefficients on a small set.
noncomputable def extractR (P : Measure Ω) {X : Finset Blk} (ζ : Ω → Field σ hσ X)
    (R : Field σ hσ X → ℂ) (g μ : ℂ) (ct : ℝ) : Fin 6 → ℂ :=
  let restr := restrictSmooth σ hσ X
  let one := restr (cst 1)
  let j := fun (m : ℕ) (f : Field σ hσ X) =>
    iteratedDeriv m (fun t : ℝ => averagedR P ζ R (t • f)) 0
  remainderCoefficients X.card g μ ct (j 0 one) (j 2 one) (j 4 one)
    (fun ν => let y := restr (crdF ν (bar X ν))
      (j 2 (one + y) - j 2 one - j 2 y) / 2)

-- Polynomial matched to the low derivatives.
noncomputable def extractionPolynomial (a : Fin 6 → ℂ) (t : ℝ) (dt : Fin 3 → ℝ) : ℂ :=
  a 0 * (t : ℂ) ^ 4 + a 1 * (t : ℂ) ^ 2 +
    (∑ ν : Fin 3, a (ν.castAdd 3 + 2) * (t : ℂ) * (dt ν : ℂ)) + a 5

-- Value of the field on the chosen block.
noncomputable def blockValue {l : Blk} (φ : Field σ hσ {l}) (y : E3) : ℝ :=
  fieldTrace φ ⟨l, mem_singleton_self l⟩ (zeroIndex 2) y

-- First derivative along a coordinate.
noncomputable def blockPartial {l : Blk} (φ : Field σ hσ {l}) (ν : Fin 3) (y : E3) : ℝ :=
  fieldTrace φ ⟨l, mem_singleton_self l⟩
    ⟨Pi.single ν 1, mem_mi.2 (by fin_cases ν <;> simp)⟩ y

-- Difference of covariance powers after scaling.
noncomputable def covariancePower (L : ℕ) (d : ℝ) (D : Cov) (p : ℕ) (y : E3) : ℝ :=
  ((L : ℝ) ^ (2 * d) * D.C ((L : ℝ) • y)) ^ p - D.Cp y ^ p

-- Kernel section used for the bilocal subtraction.
noncomputable def covarianceSection (L : ℕ) (d : ℝ) (D : Cov) (p : ℕ)
    (W : Finset Blk) (x : E3) : ℝ :=
  ∫ y in {y | (x, y) ∈ tX W}, covariancePower L d D p (x - y)

-- Local part of the second-order contractions.
noncomputable def extractQ {l : Blk} (L : ℕ) (d : ℝ) (D : Cov) (gL : ℂ)
    (W : Finset Blk) (φ : Field σ hσ {l}) : ℂ :=
  gL ^ 2 * ∫ x in cb l,
    let t : ℂ := blockValue φ x
    let c : ℂ := D.Cp 0
    36 * (covarianceSection L d D 2 W x : ℂ) * (t ^ 4 - 6 * c * t ^ 2 + 3 * c ^ 2) +
    48 * (covarianceSection L d D 3 W x : ℂ) * (t ^ 2 - c) +
    12 * (covarianceSection L d D 4 W x : ℂ)

-- Contribution of a small remainder on a given block.
noncomputable def localExtractR {l : Blk} (L : ℕ) (d : ℝ) (W : Finset Blk)
    (a : Finset Blk → Fin 6 → ℂ) (φ : Field σ hσ {l}) : ℂ :=
  ∑ X ∈ FSp.clos L W, ∑ x ∈ X.filter (fun x => up (L := L) x = l),
    ∫ y in cb x,
      extractionPolynomial (a X)
        ((L : ℝ) ^ (-d) * blockValue φ ((L : ℝ)⁻¹ • y))
        (fun ν => (L : ℝ) ^ (-d - 1) * blockPartial φ ν ((L : ℝ)⁻¹ • y))

-- Vacuum part of the extraction.
noncomputable def extractF₀ (L : ℕ) (d : ℝ) (D : Cov) (gL : ℂ)
    (W : Finset Blk) (l : Blk) (a : Finset Blk → Fin 6 → ℂ) : ℂ :=
  12 * gL ^ 2 * (∫ x in cb l, covarianceSection L d D 4 W x : ℝ) +
    ∑ X ∈ FSp.clos L W, ∑ _x ∈ X.filter (fun x => up (L := L) x = l),
      wickConstant ((L : ℝ) ^ (-(2 * d)) * D.Cp 0) (a X)

-- Field-dependent part of the extraction.
noncomputable def extractF₁ {l : Blk} (L : ℕ) (d : ℝ) (D : Cov) (gL : ℂ)
    (W : Finset Blk) (a : Finset Blk → Fin 6 → ℂ) (φ : Field σ hσ {l}) : ℂ :=
  extractQ L d D gL W φ + localExtractR L d W a φ - extractF₀ L d D gL W l a

end ExtractionData

theorem updatedWeight (S : Finset (Finset Blk)) (l : Blk) (V : ℂ)
    (F₀ F₁ : Finset Blk → Blk → ℂ) :
    newW (fun _ => Complex.exp (-V)) (fun W l => Complex.exp (F₀ W l + F₁ W l)) S l =
      Complex.exp (∑ W ∈ S.filter (fun W => l ∈ W), F₀ W l) *
        Complex.exp (-(V - ∑ W ∈ S.filter (fun W => l ∈ W), F₁ W l)) := by
  rw [newW, ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add, sum_add_distrib]
  congr 1
  ring

section ConcreteModel

open FC

variable {σ : ℕ} {hσ : 2 ≤ σ}

-- Evaluation of a Sobolev field through its trace.
noncomputable def fieldValue {X : Finset Blk} (φ : Field σ hσ X) (y : E3) : ℝ :=
  ∑ x : X, (cb x.val).indicator (fieldTrace φ x (zeroIndex 2)) y

-- Integral of the Wick interaction.
noncomputable def potential {X : Finset Blk} (Y : Set E3) (g m : ℂ) (c : ℝ)
    (φ : Field σ hσ X) : ℂ :=
  ∑ x : X, ∫ y in Y ∩ cb x.val,
    let t := fieldTrace φ x (zeroIndex 2) y
    g * (wick4 c t : ℂ) + m * (wick2 c t : ℂ)

-- Difference between fluctuating and background block weights.
noncomputable def localP {l : Blk} (g m : ℂ) (c ct : ℝ)
    (ζ φ : Field σ hσ {l}) : ℂ :=
  Complex.exp (-potential Set.univ g m c (ζ + φ)) - Complex.exp (-potential Set.univ g m ct φ)

-- Second-order activity with weighted kernels.
noncomputable def localQ (L j : ℕ) {X : Finset Blk} (g : ℂ) (C : E3 → ℝ)
    (w : WeightedKernels) (φ : Field σ hσ X) : ℂ :=
  if IsPoly L j X then
    g ^ 2 * ∫ z in tX X,
      let u := fieldValue φ z.1
      let v := fieldValue φ z.2
      let y := z.1 - z.2
      let r : R3 := WithLp.toLp 2 y
      8 * w.rep 0 r * (W33 u v (C 0) (C y) : ℂ) -
        18 * w.rep 1 r * (W22 u v (C 0) (C y) : ℂ) -
        24 * w.rep 2 r * (W11 u v (C 0) (C y) : ℂ)
  else 0

@[simp] theorem localQ_zero_kernel (L j : ℕ) {X : Finset Blk} (g : ℂ) (C : E3 → ℝ)
    (φ : Field σ hσ X) : localQ L j g C 0 φ = 0 := by
  have hd : QuasiMeasurePreserving (fun z : E3 × E3 => z.1 - z.2)
      (volume : Measure (E3 × E3)) volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_fst.comp
      (measurePreserving_sub_prod (volume : Measure E3) volume).quasiMeasurePreserving
  have he := (PiLp.volume_preserving_toLp (ι := Fin 3)).quasiMeasurePreserving.comp hd
  unfold localQ
  split_ifs
  · suffices h : (∫ z in tX X,
        8 * (0 : WeightedKernels).rep 0 (WithLp.toLp 2 (z.1 - z.2)) *
          (W33 (fieldValue φ z.1) (fieldValue φ z.2) (C 0) (C (z.1 - z.2)) : ℂ) -
        18 * (0 : WeightedKernels).rep 1 (WithLp.toLp 2 (z.1 - z.2)) *
          (W22 (fieldValue φ z.1) (fieldValue φ z.2) (C 0) (C (z.1 - z.2)) : ℂ) -
        24 * (0 : WeightedKernels).rep 2 (WithLp.toLp 2 (z.1 - z.2)) *
          (W11 (fieldValue φ z.1) (fieldValue φ z.2) (C 0) (C (z.1 - z.2)) : ℂ)) = 0 by
      rw [h, mul_zero]
    rw [← integral_zero (G := ℂ) (μ := (volume : Measure (E3 × E3)).restrict (tX X))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (he.ae_eq (WeightedKernels.rep_zero 0)),
      ae_restrict_of_ae (he.ae_eq (WeightedKernels.rep_zero 1)),
      ae_restrict_of_ae (he.ae_eq (WeightedKernels.rep_zero 2))] with z h₀ h₁ h₂
    simp only [Function.comp_apply] at h₀ h₁ h₂
    rw [h₀, h₁, h₂]
    ring
  · rfl

-- Couplings, remainder and kernels at one scale.
structure StepInput (σ : ℕ) (hσ : 2 ≤ σ) where
  g : ℂ
  m : ℂ
  w : WeightedKernels
  R : ∀ X : Finset Blk, Field σ hσ X → ℂ

-- Vanishing off connected nonempty polymers.
def SupportedOnPolymers (L j : ℕ) (K : ∀ X : Finset Blk, Field σ hσ X → ℂ) : Prop :=
  ∀ X, ¬ IsPoly L j X → ∀ φ, K X φ = 0

-- Full input activity including the quadratic term.
noncomputable def stepInputK (L j : ℕ) (C : E3 → ℝ) (u : StepInput σ hσ)
    (X : Finset Blk) (φ : Field σ hσ X) : ℂ :=
  localQ L j u.g C u.w φ * Complex.exp (-potential Set.univ u.g u.m (C 0) φ) + u.R X φ

theorem stepInputK_supported {L j : ℕ} (C : E3 → ℝ) {u : StepInput σ hσ}
    (hR : SupportedOnPolymers L j u.R) : SupportedOnPolymers L j (stepInputK L j C u) := by
  intro X hX φ
  simp [stepInputK, localQ, hX, hR X hX φ]

@[simp] theorem stepInputK_initial (L j : ℕ) (C : E3 → ℝ) (g m : ℂ)
    (X : Finset Blk) (φ : Field σ hσ X) :
    stepInputK L j C ⟨g, m, 0, fun _ _ => 0⟩ X φ = 0 := by
  simp [stepInputK]

-- New quartic and mass coefficients.
noncomputable def nextCouplings (L : ℕ) (d : ℝ) (D : Cov) (g m : ℂ)
    (a : Finset Blk → Fin 6 → ℂ) : ℂ × ℂ :=
  let gL := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * g
  let mL := ((L : ℝ) ^ (3 - 2 * d) : ℝ) * m
  let α₄ := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, a X 0
  let α₂ := ((L : ℝ) ^ (3 - 2 * d) : ℝ) * ∑ X ∈ sm L FSp.Δ₀, a X 1
  (gL - 36 * (∫ y, covariancePower L d D 2 y : ℝ) * gL ^ 2 - α₄,
   mL - 48 * (∫ y, covariancePower L d D 3 y : ℝ) * gL ^ 2 - α₂ - 6 * (D.Cp 0 : ℂ) * α₄)

-- Activity after reblocking and extraction.
noncomputable def concreteK (L : ℕ) (hL : Odd L) (d : ℝ) (D : Cov)
    (P : Measure Ω) (ζ : Ω → Sm) (u : StepInput σ hσ)
    (Z : Finset Blk) (φ : Field σ hσ Z) : ℂ :=
  let gL : ℂ := ((L : ℝ) ^ (3 - 4 * d) : ℝ) * u.g
  let ct := (L : ℝ) ^ (-(2 * d)) * D.Cp 0
  let a := fun X : Finset Blk => extractR P (fun sample => restrictSmooth σ hσ X (ζ sample))
    (u.R X) u.g u.m ct
  let F₀ := fun W l => extractF₀ L d D gL W l a
  let F := fun W l => if hl : l ∈ Z then
    F₀ W l + extractF₁ L d D gL W a (restrictField (singleton_subset_iff.2 hl) φ)
    else 0
  let E₀ := fun l => ∑ W ∈ sm L l, F₀ W l
  let omitWeight := fun x => if hx : (up (L := L) x) ∈ Z then
    Complex.exp (-potential Set.univ u.g u.m ct
      (shrinkField hL d (X := {x}) (fun _ hy => (mem_singleton.1 hy).symm ▸ hx) φ))
    else 1
  let K := fun X sample => if hX : ∀ x ∈ X, up (L := L) x ∈ Z then
    stepInputK L 0 D.C u X (restrictSmooth σ hσ X (ζ sample) + shrinkField hL d hX φ)
    else 0
  let p := fun x sample => if hx : (up (L := L) x) ∈ Z then
    localP u.g u.m (D.C 0) ct (restrictSmooth σ hσ {x} (ζ sample))
      (shrinkField hL d (X := {x}) (fun _ hy => (mem_singleton.1 hy).symm ▸ hx) φ)
    else 0
  if IsPoly L 1 Z then finiteStep L P (nb Z) omitWeight K p F E₀ Z else 0

theorem concreteK_supported (L : ℕ) (hL : Odd L) (d : ℝ) (D : Cov)
    (P : Measure Ω) (ζ : Ω → Sm) (u : StepInput σ hσ) :
    SupportedOnPolymers L 1 (concreteK L hL d D P ζ u) := by
  intro Z hZ φ
  simp [concreteK, hZ]

-- Four output coordinates of one step.
noncomputable def concreteStep (L : ℕ) (hL : Odd L) (d : ℝ) (D : Cov)
    (P : Measure Ω) (ζ : Ω → Sm) (v : WeightedKernels) (u : StepInput σ hσ) : StepInput σ hσ :=
  let ct := (L : ℝ) ^ (-(2 * d)) * D.Cp 0
  let a := fun X : Finset Blk => extractR P (fun sample => restrictSmooth σ hσ X (ζ sample))
    (u.R X) u.g u.m ct
  let gm := nextCouplings L d D u.g u.m a
  let w := v + u.w.dilate L d (by exact_mod_cast (Nat.succ_le_of_lt hL.pos))
  { g := gm.1
    m := gm.2
    w := w
    R := fun Z φ => concreteK L hL d D P ζ u Z φ -
      localQ L 1 gm.1 D.Cp w φ * Complex.exp (-potential Set.univ gm.1 gm.2 (D.Cp 0) φ) }

theorem concreteStep_supported (L : ℕ) (hL : Odd L) (d : ℝ) (D : Cov)
    (P : Measure Ω) (ζ : Ω → Sm) (v : WeightedKernels) (u : StepInput σ hσ) :
    SupportedOnPolymers L 1 (concreteStep L hL d D P ζ v u).R := by
  intro Z hZ φ
  simp [concreteStep, concreteK_supported L hL d D P ζ u Z hZ φ, localQ, hZ]

theorem potential_restrictSmooth (P : CPar) {L j : ℕ} (hL : Odd L)
    {X : Finset Blk} (hσ : 2 ≤ P.σ) (hX : ∀ x ∈ X, x.lev = j) (φ : Sm) (g m c : ℝ) :
    potential Set.univ (g : ℂ) (m : ℂ) c (restrictSmooth P.σ hσ X (lv P L j φ)) =
      ((∑ x ∈ X, (fsp P L hL).loc x (FSp.cV g m c) φ) : ℝ) := by
  simp only [potential, Set.univ_inter, Complex.ofReal_sum]
  rw [← Finset.sum_coe_sort X (fun x => (((fsp P L hL).loc x (FSp.cV g m c) φ) : ℂ))]
  apply Finset.sum_congr rfl
  intro x _
  rw [FSp.loc, ← integral_complex_ofReal]
  apply setIntegral_congr_fun (cb_meas x.val)
  intro y hy
  have hv := trace_restrictSmooth (hσ := hσ) (lv P L j φ) x (zeroIndex 2) (cb_sub_cube hy)
  have hzero : pa (zeroIndex 2).val (lv P L j φ) = lv P L j φ := pa_zero _
  rw [hzero] at hv
  simp only [hv, FSp.evj, fsp, evl, lv_apply, hX x.val x.property,
    LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, FSp.cV, Matrix.cons_val, zero_mul, add_zero, wick2, wick4]
  push_cast
  ring

end ConcreteModel

end ConformalPhi4.BMS
