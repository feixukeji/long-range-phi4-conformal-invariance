/- The infrared limit at fixed ultraviolet length. See `theoremFLimitFamily_of_data`. -/
import ConformalPhi4.ThFH
import ConformalPhi4.Main

open MeasureTheory Filter Set

namespace ConformalPhi4.Flow.FC

-- Data sufficient for the infrared limit at fixed smoothing length.
def HasTheoremFData (Δ : ℝ) (ρ : Mollifier R3) {a : ℝ} (ha : 0 < a) (g m : ℝ) : Prop :=
  ∃ (s : SD) (v : VB s) (η : ℝ) (mw : ℕ) (ℓ : ℝ),
    s.D.Δ = Δ ∧ HΔ s ∧ SM v ∧ SMw v η mw ∧ 2 ≤ s.N ∧
    Nonempty (InsD v) ∧ RhoOf s.D ρ ℓ ∧ 0 < ℓ ∧ s.D.Nrm ∧ Bare v ρ ℓ ha g m

theorem weak_limit_of_theoremFData {Δ : ℝ} {ρ : Mollifier R3} {a : ℝ} {ha : 0 < a}
    {g m : ℝ} (h : HasTheoremFData Δ ρ ha g m) :
    ∃ ν₁ : Measure (Field R3), IsProbabilityMeasure ν₁ ∧
      ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop →
        (∃ ν : ℕ → Measure (Field R3), ∀ n, IsCutoffMeasure Δ ρ χ ha (b n) g m (ν n)) ∧
        ∀ ν : ℕ → Measure (Field R3),
          (∀ n, IsCutoffMeasure Δ ρ χ ha (b n) g m (ν n)) → WeakLim ν atTop ν₁ := by
  obtain ⟨s, v, η, mw, ℓ, rfl, hΔ, hS, hW, hN, ⟨I⟩, hρ, hℓ, hn, Ba⟩ := h
  obtain ⟨ν₁, hp, hlim⟩ := theorem_F_weak ha hΔ hS hW hN I hρ hℓ hn Ba irCutoff
  have hΔ0 : 0 < s.D.Δ := lt_trans (by norm_num) s.D.hΔ
  have hΔ1 : 2 * s.D.Δ ≤ Module.finrank ℝ R3 := by
    rw [show Module.finrank ℝ R3 = 3 by simp]
    push_cast
    linarith [hΔ.Δ34]
  obtain ⟨μ, hμ⟩ := FracGauss.exists_fractional (E := R3) hΔ0 hΔ1
  refine ⟨ν₁, hp, fun χ b hb ht => ⟨?_, hlim χ b hb ht⟩⟩
  exact ⟨fun n => (μ.tilted fun φ => -action s.D.Δ ρ χ ha (b n) g m φ).map (CutMeas.Tm ρ ha),
    fun n => CutMeas.exists_cutoff ρ ha χ (hb n) hμ (Ba.gpos ha hℓ) m⟩

-- Simultaneous choice of critical parameters and hypotheses for all positive lengths.
def TheoremFDataFamily : Prop :=
  ∀ ρ : Mollifier R3, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, ∀ (a : ℝ) (ha : 0 < a),
        let Δ := (3 - ε) / 4
        HasTheoremFData Δ ρ ha
          (a ^ (-(3 - 4 * Δ)) * g) (a ^ (-(3 - 2 * Δ)) * μc g)

-- Existence and common infrared limit for all admissible profiles and diverging radii.
def TheoremFLimitFamily : Prop :=
  ∀ ρ : Mollifier R3, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    ∃ (g₁ g₂ : ℝ) (μc : ℝ → ℝ), 0 < g₁ ∧ g₁ < g₂ ∧
      ∀ g ∈ Ioo g₁ g₂, ∀ (a : ℝ) (ha : 0 < a),
        let Δ := (3 - ε) / 4
        let gₐ := a ^ (-(3 - 4 * Δ)) * g
        let mₐ := a ^ (-(3 - 2 * Δ)) * μc g
        ∃ ν₁ : Measure (Field R3), IsProbabilityMeasure ν₁ ∧
          ∀ (χ : IRCutoff R3) (b : ℕ → ℝ), (∀ n, 0 < b n) → Tendsto b atTop atTop →
            (∃ ν : ℕ → Measure (Field R3),
              ∀ n, IsCutoffMeasure Δ ρ χ ha (b n) gₐ mₐ (ν n)) ∧
            ∀ ν : ℕ → Measure (Field R3),
              (∀ n, IsCutoffMeasure Δ ρ χ ha (b n) gₐ mₐ (ν n)) → WeakLim ν atTop ν₁

theorem theoremFLimitFamily_of_data (h : TheoremFDataFamily) : TheoremFLimitFamily := by
  intro ρ
  obtain ⟨ε₀, hε₀, hex⟩ := h ρ
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨g₁, g₂, μc, h₁, h₂, hdata⟩ := hex ε hε
  exact ⟨g₁, g₂, μc, h₁, h₂, fun g hg a ha => weak_limit_of_theoremFData (hdata g hg a ha)⟩

end ConformalPhi4.Flow.FC
