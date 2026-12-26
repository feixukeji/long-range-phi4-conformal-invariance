/- The field space and its measurable structure. See `cexp_sub_le`. -/
import ConformalPhi4.Shape
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun

-- Three-dimensional coordinate space.
abbrev E3 := Fin 3 → ℝ

-- Cube at a block in the units of its layer.
def cb (x : Blk) : Set E3 := {y | ∀ k, (x.pos k : ℝ) - 1 / 2 ≤ y k ∧ y k < (x.pos k : ℝ) + 1 / 2}

lemma cb_eq (x : Blk) : cb x =
    Set.pi Set.univ fun k => Set.Ico ((x.pos k : ℝ) - 1 / 2) ((x.pos k : ℝ) + 1 / 2) := by
  ext y; simp [cb, Set.mem_pi]

lemma cb_meas (x : Blk) : MeasurableSet (cb x) := by
  rw [cb_eq]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cb_vol (x : Blk) : (volume : Measure E3) (cb x) = 1 := by
  rw [cb_eq, volume_pi_pi]
  simp only [Real.volume_Ico]
  refine prod_eq_one fun k _ => ?_
  rw [show (x.pos k : ℝ) + 1 / 2 - ((x.pos k : ℝ) - 1 / 2) = 1 by ring, ENNReal.ofReal_one]

instance cb_prob (x : Blk) : IsProbabilityMeasure ((volume : Measure E3).restrict (cb x)) :=
  ⟨by rw [Measure.restrict_apply_univ, cb_vol]⟩

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ}

-- Field space with evaluation and derivative maps.
structure FSp (F : Fld 𝔽 L) where
  h : ℝ
  h_pos : 0 < h

  dφ : ℝ

  ev : E3 → 𝔽 →ₗ[ℝ] ℝ

  dv : Fin 3 → E3 → 𝔽 →ₗ[ℝ] ℝ
  ev_meas : Measurable fun q : 𝔽 × E3 => ev q.2 q.1
  dv_meas : ∀ ν, Measurable fun q : 𝔽 × E3 => dv ν q.2 q.1
  ev_le : ∀ (x : Blk) (y : E3), y ∈ cb x → ∀ φ,
    |(L : ℝ) ^ ((x.lev : ℝ) * dφ) * ev ((L : ℝ) ^ x.lev • y) φ| ≤ h * F.p x φ
  dv_le : ∀ (x : Blk) (y : E3) (ν : Fin 3), y ∈ cb x → ∀ φ,
    |(L : ℝ) ^ ((x.lev : ℝ) * (dφ + 1)) * dv ν ((L : ℝ) ^ x.lev • y) φ| ≤ h * F.p x φ

  lip : ∀ (x x' : Blk) (y y' : E3), x.lev = x'.lev → Tch L x x' → y ∈ cb x → y' ∈ cb x' → ∀ φ,
    |(L : ℝ) ^ ((x.lev : ℝ) * dφ) * (ev ((L : ℝ) ^ x.lev • y) φ - ev ((L : ℝ) ^ x.lev • y') φ)| ≤
      6 * h * ‖y - y'‖ * (F.p x φ + F.p x' φ)

  Q_hom : ∀ x (t : ℝ) φ, F.Q x (t • φ) = t ^ 2 * F.Q x φ

namespace FSp

variable {F : Fld 𝔽 L} (E : FSp F)

-- Value of the rescaled field.
noncomputable def evj (j : ℕ) (y : E3) : 𝔽 →ₗ[ℝ] ℝ := ((L : ℝ) ^ ((j : ℝ) * E.dφ)) • E.ev ((L : ℝ) ^ j • y)

-- Coordinate derivative of the rescaled field.
noncomputable def dvj (j : ℕ) (ν : Fin 3) (y : E3) : 𝔽 →ₗ[ℝ] ℝ :=
  ((L : ℝ) ^ ((j : ℝ) * (E.dφ + 1))) • E.dv ν ((L : ℝ) ^ j • y)

lemma evj_le {x : Blk} {y : E3} (hy : y ∈ cb x) (φ : 𝔽) : |E.evj x.lev y φ| ≤ E.h * F.p x φ := by
  simpa [evj] using E.ev_le x y hy φ

lemma dvj_le {x : Blk} {y : E3} (hy : y ∈ cb x) (ν : Fin 3) (φ : 𝔽) :
    |E.dvj x.lev ν y φ| ≤ E.h * F.p x φ := by
  simpa [dvj] using E.dv_le x y ν hy φ

lemma evj_meas (j : ℕ) : Measurable fun q : 𝔽 × E3 => E.evj j q.2 q.1 := by
  have h1 : Measurable fun q : 𝔽 × E3 => ((q.1, (L : ℝ) ^ j • q.2) : 𝔽 × E3) :=
    measurable_fst.prodMk (show Measurable fun q : 𝔽 × E3 => (L : ℝ) ^ j • q.2 from
      measurable_snd.const_smul ((L : ℝ) ^ j))
  exact (E.ev_meas.comp h1).const_mul _

lemma dvj_meas (j : ℕ) (ν : Fin 3) : Measurable fun q : 𝔽 × E3 => E.dvj j ν q.2 q.1 := by
  have h1 : Measurable fun q : 𝔽 × E3 => ((q.1, (L : ℝ) ^ j • q.2) : 𝔽 × E3) :=
    measurable_fst.prodMk (show Measurable fun q : 𝔽 × E3 => (L : ℝ) ^ j • q.2 from
      measurable_snd.const_smul ((L : ℝ) ^ j))
  exact ((E.dv_meas ν).comp h1).const_mul _

-- Normalized integral of the fourth power.
noncomputable def q (x : Blk) (φ : 𝔽) : ℝ := E.h⁻¹ ^ 4 * ∫ y in cb x, E.evj x.lev y φ ^ 4

lemma q_nonneg (x : Blk) (φ : 𝔽) : 0 ≤ E.q x φ :=
  mul_nonneg (by have := E.h_pos; positivity) (integral_nonneg fun y => by positivity)

-- Pointwise bound on the field on a small polymer.
def B2 : Prop := ∀ γ > 0, ∃ K, 0 ≤ K ∧ ∀ x φ, F.p x φ ^ 2 ≤ K * Real.exp (γ * E.q x φ + F.Q x φ)

variable {E}

lemma q_hom (x : Blk) (t : ℝ) (φ : 𝔽) : E.q x (t • φ) = t ^ 4 * E.q x φ := by
  rw [q, q]
  simp only [map_smul, smul_eq_mul, mul_pow]
  rw [integral_const_mul]; ring

theorem B2.sob (hB : E.B2) : ∃ K, 0 ≤ K ∧ ∀ x φ, F.p x φ ^ 2 ≤ K * (1 + F.Q x φ + E.q x φ) := by
  obtain ⟨K, hK, h⟩ := hB 1 one_pos
  refine ⟨K * Real.exp 2, by positivity, fun x φ => ?_⟩
  have hQ := F.Q_nonneg x φ
  have hq := E.q_nonneg x φ
  set s := 1 + F.Q x φ + E.q x φ with hs
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  set t : ℝ := (Real.sqrt s)⁻¹ with ht
  have ht2 : t ^ 2 = s⁻¹ := by rw [ht, inv_pow, Real.sq_sqrt hs0.le]
  have h1 := h x (t • φ)
  rw [E.Q_hom, q_hom, map_smul_eq_mul, mul_pow, Real.norm_eq_abs, sq_abs, ht2,
    show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2] at h1
  have h2 : 1 * (s⁻¹ ^ 2 * E.q x φ) + s⁻¹ * F.Q x φ ≤ 2 := by
    have h3 : s⁻¹ * E.q x φ ≤ 1 := by rw [inv_mul_le_iff₀ hs0]; linarith
    have h4 : s⁻¹ * F.Q x φ ≤ 1 := by rw [inv_mul_le_iff₀ hs0]; linarith
    have h5 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
    have h6 : 0 ≤ s⁻¹ * E.q x φ := mul_nonneg (inv_nonneg.2 hs0.le) hq
    have h7 : 0 ≤ s⁻¹ := inv_nonneg.2 hs0.le
    nlinarith
  have h3 : s⁻¹ * F.p x φ ^ 2 ≤ K * Real.exp 2 := h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hK)
  rw [inv_mul_le_iff₀ hs0] at h3
  linarith

theorem B2.absorb (hB : E.B2) (d : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ x φ,
    (1 + F.p x φ) ^ d ≤ C * Real.exp (η * (F.Q x φ + E.q x φ)) := by
  obtain ⟨K, hK, h⟩ := hB.sob
  refine ⟨(2 + K) ^ d * ((d.factorial : ℝ) / η ^ d) * Real.exp η, by positivity, fun x φ => ?_⟩
  have hQ := F.Q_nonneg x φ
  have hq := E.q_nonneg x φ
  set s := 1 + F.Q x φ + E.q x φ with hs
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hp : 0 ≤ F.p x φ := apply_nonneg _ _
  have h1 : 1 + F.p x φ ≤ (2 + K) * s := by
    have h2 := h x φ
    rw [← hs] at h2
    nlinarith [sq_nonneg (F.p x φ - 1)]
  have h3 : s ^ d ≤ (d.factorial : ℝ) / η ^ d * Real.exp (η * s) := by
    have h4 := Real.pow_div_factorial_le_exp (η * s) (by positivity) d
    rw [div_le_iff₀ (by positivity), mul_pow] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc (1 + F.p x φ) ^ d ≤ ((2 + K) * s) ^ d := pow_le_pow_left₀ (by positivity) h1 d
    _ = (2 + K) ^ d * s ^ d := mul_pow _ _ _
    _ ≤ (2 + K) ^ d * ((d.factorial : ℝ) / η ^ d * Real.exp (η * s)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [hs, show η * (1 + F.Q x φ + E.q x φ) = η + η * (F.Q x φ + E.q x φ) by ring, Real.exp_add]; ring

end FSp

lemma cexp_sub_le {a b : ℂ} {r : ℝ} (ha : a.re ≤ r) (hb : b.re ≤ r) :
    ‖Complex.exp a - Complex.exp b‖ ≤ Real.exp r * ‖a - b‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ r} := convex_halfSpace_le (𝕜 := ℝ) (f := Complex.re)
    ⟨fun _ _ => rfl, fun c z => by simp⟩ r
  exact hc.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℂ) (f := Complex.exp) (f' := Complex.exp)
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz => by rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hz) hb ha

end Flow

end ConformalPhi4
