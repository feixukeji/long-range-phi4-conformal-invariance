/- The cutoff model and properties of its possible limits. See `Mollifier.hasCompactSupport_shift`. -/
import ConformalPhi4.Covariance
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open MeasureTheory Filter Topology OnePoint
open scoped SchwartzMap ContDiff RealInnerProductSpace FourierTransform BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace ConformalPhi4

noncomputable section

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

-- Real tempered distributions with the weak dual topology.
abbrev Field := WeakDual ℝ 𝓢(E, ℝ)

instance : MeasurableSpace (Field E) := borel _
instance : BorelSpace (Field E) := ⟨rfl⟩

variable {E}

-- Weak convergence against bounded continuous functions.
def WeakLim {α : Type*} (ν : α → Measure (Field E)) (l : Filter α) (ν₀ : Measure (Field E)) : Prop :=
  ∀ G : Field E →ᵇ ℝ, Tendsto (fun a => ∫ φ, G φ ∂(ν a)) l (𝓝 (∫ φ, G φ ∂ν₀))

-- Complexification of a real Schwartz function.
def toC (f : 𝓢(E, ℝ)) : 𝓢(E, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM f

-- Variance form with Fourier phase normalized by two pi.
def covForm (Δ : ℝ) (f : 𝓢(E, ℝ)) : ℝ :=
  ∫ k : E, ‖𝓕 (toC f) k‖ ^ 2 * (2 * Real.pi * ‖k‖) ^ (-(Module.finrank ℝ E - 2 * Δ))

-- Gaussian law specified by the fractional characteristic functional.
def IsFractionalGaussian (Δ : ℝ) (μ : Measure (Field E)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ f : 𝓢(E, ℝ),
    ∫ φ : Field E, Complex.exp (Complex.I * (φ f : ℂ)) ∂μ = Complex.exp (-(covForm Δ f : ℂ) / 2)

-- Smooth radial compactly supported kernel of integral one.
structure Mollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] where
  toFun : E → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  compact : HasCompactSupport toFun
  invariant : ∀ (A : E ≃ₗᵢ[ℝ] E) x, toFun (A x) = toFun x
  integral_eq_one : ∫ x, toFun x = 1

-- Nonnegative smooth radial profile equal to one near zero.
structure IRCutoff (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  toFun : E → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) toFun
  compact : HasCompactSupport toFun
  nonneg : ∀ x, 0 ≤ toFun x
  invariant : ∀ (A : E ≃ₗᵢ[ℝ] E) x, toFun (A x) = toFun x
  eq_one : ∀ᶠ x in 𝓝 (0 : E), toFun x = 1

-- Translated and dilated smoothing kernel.
def Mollifier.shift (ρ : Mollifier E) (a : ℝ) (x : E) : E → ℝ :=
  fun y => a⁻¹ ^ Module.finrank ℝ E * ρ.toFun (a⁻¹ • (x - y))

lemma Mollifier.contDiff_shift (ρ : Mollifier E) (a : ℝ) (x : E) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ρ.shift a x) :=
  contDiff_const.mul (ρ.smooth.comp ((contDiff_const.sub contDiff_id).const_smul a⁻¹))

lemma Mollifier.hasCompactSupport_shift (ρ : Mollifier E) {a : ℝ} (ha : 0 < a) (x : E) :
    HasCompactSupport (ρ.shift a x) := by
  have h : HasCompactSupport (fun y => ρ.toFun (a⁻¹ • (x - y))) :=
    ρ.compact.comp_homeomorph ((Homeomorph.subLeft x).trans
      (Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')))
  exact h.mul_left

-- Convolution of the field and the smoothing kernel.
def Mollifier.smear (ρ : Mollifier E) {a : ℝ} (ha : 0 < a) (φ : Field E) (x : E) : ℝ :=
  φ ((ρ.hasCompactSupport_shift ha x).toSchwartzMap (ρ.contDiff_shift a x))

-- Point variance used in the Wick polynomials.
def Mollifier.wickConst (ρ : Mollifier E) (Δ : ℝ) {a : ℝ} (ha : 0 < a) : ℝ :=
  covForm Δ ((ρ.hasCompactSupport_shift ha 0).toSchwartzMap (ρ.contDiff_shift a 0))

-- Second Wick power at variance c.
def wick2 (c t : ℝ) : ℝ := t ^ 2 - c
-- Fourth Wick power at variance c.
def wick4 (c t : ℝ) : ℝ := t ^ 4 - 6 * c * t ^ 2 + 3 * c ^ 2

-- Spatial integral of the cutoff interaction.
def action (Δ : ℝ) (ρ : Mollifier E) (χ : IRCutoff E) {a : ℝ} (ha : 0 < a) (b g m : ℝ)
    (φ : Field E) : ℝ :=
  ∫ x : E, χ.toFun (b⁻¹ • x) *
    (g * wick4 (ρ.wickConst Δ ha) (ρ.smear ha φ x) + m * wick2 (ρ.wickConst Δ ha) (ρ.smear ha φ x))

-- Law of the smoothed field under the normalized exponential weight.
def IsCutoffMeasure (Δ : ℝ) (ρ : Mollifier E) (χ : IRCutoff E) {a : ℝ} (ha : 0 < a)
    (b g m : ℝ) (ν : Measure (Field E)) : Prop :=
  ∃ (μ : Measure (Field E)) (T : Field E → Field E),
    IsFractionalGaussian Δ μ ∧ Measurable T ∧
    (∀ φ f, T φ f = ∫ x, ρ.smear ha φ x * f x) ∧
    IsProbabilityMeasure ν ∧ ν = (μ.tilted fun φ => - action Δ ρ χ ha b g m φ).map T

-- Translation, orthogonal and dilation symmetries in finite-dimensional distributions.
structure IsScaleInvariantField (Δ : ℝ) (ν : Measure (Field E)) : Prop where
  transl : ∀ (c : E) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)), (∀ i x, g i x = f i (x - c)) →
    ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))
  rot : ∀ (A : E ≃ₗᵢ[ℝ] E) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)), (∀ i x, g i x = f i (A x)) →
    ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))
  scale : ∀ (r : ℝ) (_ : 0 < r) (n : ℕ) (f g : Fin n → 𝓢(E, ℝ)),
    (∀ i x, g i x = r ^ (Δ - Module.finrank ℝ E) * f i (r⁻¹ • x)) →
    ν.map (fun (φ : Field E) i => φ (g i)) = ν.map (fun (φ : Field E) i => φ (f i))

-- Exclusion of a centered Gaussian characteristic functional.
def NonGaussian (ν : Measure (Field E)) : Prop :=
  ¬ ∃ Q : 𝓢(E, ℝ) → ℝ, ∀ f : 𝓢(E, ℝ),
    ∫ φ : Field E, Complex.exp (Complex.I * (φ f : ℂ)) ∂ν = Complex.exp (-(Q f : ℂ) / 2)

-- Infrared limit followed by the ultraviolet limit at geometric scales.
def IsIteratedLimit (Δ : ℝ) (ρ : Mollifier E) (χ : IRCutoff E) (L : ℝ) (hL : 1 < L) (g m : ℝ)
    (ν : Measure (Field E)) : Prop :=
  ∃ (ν₂ : ℤ → ℤ → Measure (Field E)) (ν₁ : ℤ → Measure (Field E)),
    (∀ r s, IsCutoffMeasure Δ ρ χ (zpow_pos (one_pos.trans hL) r) (L ^ s)
      (((L ^ r : ℝ)) ^ (-(Module.finrank ℝ E - 4 * Δ)) * g)
      (((L ^ r : ℝ)) ^ (-(Module.finrank ℝ E - 2 * Δ)) * m) (ν₂ r s)) ∧
    (∀ r, IsProbabilityMeasure (ν₁ r) ∧ WeakLim (ν₂ r) atTop (ν₁ r)) ∧
    IsProbabilityMeasure ν ∧ WeakLim ν₁ atBot ν

-- Critical scaling limit property at one mollifier and dimension.
def Conjecture1At (Δ : ℝ) (ρ : Mollifier E) (ν : Measure (Field E)) : Prop :=
  (∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧ ∀ g ∈ Set.Ioo g₁ g₂, ∀ (χ : IRCutoff E)
    (L : ℝ) (hL : 1 < L), IsIteratedLimit Δ ρ χ L hL g (μc g) ν) ∧
  IsScaleInvariantField Δ ν ∧ NonGaussian ν

-- Integral representation of the moments by continuous off-diagonal kernels.
structure HasPointwiseCorrelations (ν : Measure (Field E)) (S : ∀ n : ℕ, (Fin n → E) → ℝ) :
    Prop where
  cont : ∀ n, ContinuousOn (S n) (Conf (Fin n) E)
  integrable : ∀ n (f : Fin n → 𝓢(E, ℝ)), Integrable fun x : Fin n → E => (∏ i, f i (x i)) * S n x
  integrable_moment : ∀ n (f : Fin n → 𝓢(E, ℝ)), Integrable (fun φ : Field E => ∏ i, φ (f i)) ν
  moment : ∀ n (f : Fin n → 𝓢(E, ℝ)),
    ∫ φ : Field E, ∏ i, φ (f i) ∂ν = ∫ x : Fin n → E, (∏ i, f i (x i)) * S n x

-- Uniqueness among laws with the same finite moments.
def MomentDetermined (ν : Measure (Field E)) : Prop :=
  ∀ ν' : Measure (Field E), IsProbabilityMeasure ν' →
    (∀ n (f : Fin n → 𝓢(E, ℝ)), Integrable (fun φ : Field E => ∏ i, φ (f i)) ν' ∧
      ∫ φ : Field E, ∏ i, φ (f i) ∂ν' = ∫ φ : Field E, ∏ i, φ (f i) ∂ν) → ν' = ν

-- Jacobian law for configurations with finite images.
def GloballyConformal (Δ : ℝ) (S : ∀ n : ℕ, (Fin n → E) → ℝ) : Prop :=
  ∀ n, ∀ f ∈ Mobius E, ∀ x y : Fin n → E, Function.Injective x →
    (∀ i, f (x i) = (y i : OnePoint E)) →
    S n x = (∏ i, absJac f (x i) ^ (Δ / Module.finrank ℝ E)) * S n y

-- Three-dimensional Euclidean space.
abbrev R3 := EuclideanSpace ℝ (Fin 3)

-- Proposition specifying the full scaling-limit target.
def MainStatement : Prop :=
  ∃ (ν : ℝ → Measure (Field R3)) (S : ℝ → ∀ n : ℕ, (Fin n → R3) → ℝ),
    ∀ ρ : Mollifier R3, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀,
      Conjecture1At ((3 - ε) / 4) ρ (ν ε) ∧
      HasPointwiseCorrelations (ν ε) (S ε) ∧ MomentDetermined (ν ε) ∧
      GloballyConformal ((3 - ε) / 4) (S ε)

end

end ConformalPhi4
