/- Comparison of two renormalization steps. See `gμ`. -/
import ConformalPhi4.PairK
import ConformalPhi4.PairExt
import ConformalPhi4.Clip

open Finset MeasureTheory Filter Topology

set_option linter.unusedSectionVars false

namespace ConformalPhi4

namespace Flow

open Tiling JetN PolFun ConformalPhi4.Lattice Cluster FSp

open Classical in
section

variable {𝔽 : Type*} [AddCommGroup 𝔽] [Module ℝ 𝔽] [MeasurableSpace 𝔽] {L : ℕ} {F : Fld 𝔽 L}

-- Uniform parameters for the two coupled steps.
structure Par where
  n : ℕ
  B : ℝ
  g₀ : ℝ
  A : ℝ
  kQ : ℝ
  cP : ℝ
  Rr : ℝ
  ω₄ : ℝ
  ω₁ : ℝ
  S : ℝ
  κR : ℝ

-- Scalar inequalities on the comparison constants.
structure Par.Ok (p : Par) (E : FSp F) (K_S : ℝ) : Prop where
  n4 : 4 ≤ p.n
  B0 : 0 ≤ p.B
  g0 : 0 < p.g₀
  AB : p.A ≤ p.B
  kQ0 : 0 < p.kQ
  cP0 : 0 < p.cP
  R2 : 2 < p.Rr
  ω40 : 0 ≤ p.ω₄
  ω10 : 0 ≤ p.ω₁
  S0 : 0 ≤ p.S
  κ0 : 0 ≤ p.κR
  KS0 : 0 ≤ K_S
  sob : ∀ x φ, F.p x φ ^ 2 ≤ K_S * (1 + F.Q x φ + E.q x φ)
  fsm : Fsm E p.g₀ p.Rr (Dg L) K_S p.ω₄ p.ω₁

-- Analytic and geometric hypotheses for the step comparison.
structure StepHyp (E : FSp F) (T : Crd E) (p : Par) (r : Finset Blk → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (ζ : Bool → Ω → 𝔽) (U : Ust 𝔽) (D : Bool → Cov) (δ : ℝ) : Prop where

  ok : ∀ b, CW.Ok ⟨(D b).C, U.w1, U.w2, U.w3⟩ p.B
  Cpm : ∀ b, Measurable (D b).Cp
  Cp_le : ∀ b x, |(D b).Cp x| ≤ p.B
  Cp_sub : ∀ b x, |(D b).Cp 0 - (D b).Cp x| ≤ p.B * ‖x‖ ^ 2

  supp : ∀ b x, 1 ≤ ‖x‖ → (L : ℝ) ^ (2 * E.dφ) * (D b).C ((L : ℝ) • x) = (D b).Cp x

  good0 : ∀ b, Good p.g₀ p.A U.g U.μ ((D b).C 0)
  goodt : ∀ b, Good p.g₀ p.A U.g U.μ (E.ct (D b))
  good1 : ∀ b, Good p.g₀ p.A (gn T P (ζ b) U (D b)) (μn T P (ζ b) U (D b)) ((D b).Cp 0)

  hQ : ∀ b X, F.BdN p.n X (E.QV 0 X ⟨(D b).C, U.w1, U.w2, U.w3⟩ U.g U.μ) p.kQ
  hP : ∀ b (x : Blk), x.lev = 0 → ∀ ζ₀, F.BW p.n {x} (Pfun (fun x => E.loc x (cV U.g U.μ ((D b).C 0)))
    (fun x => E.loc x (cV U.g U.μ (E.ct (D b)))) ζ₀ x) fun φ => p.cP * F.Gh x ζ₀ φ
  hE : ∀ b (l : Blk), l.lev = 1 → ∀ Q ⊆ kids L {l},
    F.BW p.n {l} (fun φ => Real.exp (-∑ x ∈ Q, E.loc x (cV U.g U.μ (E.ct (D b))) φ)) fun _ => 2
  hF : ∀ b (l : Blk), l.lev = 1 → ∀ z : Finset Blk → ℂ, (∀ W ∈ sm L l, ‖z W‖ ≤ p.Rr) → ∀ φ f, F.p l f ≤ 1 →
    Jn p.n (fun s : ℝ => Complex.exp (E.expo l U.g U.μ (E.ct (D b)) (E.aQ U (D b)) (aR T P (ζ b) U (D b)) z
      (φ + s • f))) 0 ≤ 4 * F.G l φ
  hE0 : ∀ b (l : Blk), |E0 T P (ζ b) U (D b) l| ≤ Real.log 2

  hω : ∀ b (l : Blk), l.lev = 1 → ∀ W ∈ sm L l, (∀ y ∈ cb l, |E.aQ U (D b) W y 0| ≤ p.ω₄) ∧
    ∀ x ∈ kids L {l}, |aR T P (ζ b) U (D b) W x 0| ≤ p.ω₄ ∧ |aR T P (ζ b) U (D b) W x 2| ≤ p.ω₁ ∧
      |aR T P (ζ b) U (D b) W x 3| ≤ p.ω₁ ∧ |aR T P (ζ b) U (D b) W x 4| ≤ p.ω₁

  r0 : ∀ X, 0 ≤ r X
  rp : ∀ X, ¬ IsPoly L 0 X → U.R X = 0 ∧ r X = 0
  Rnice : ∀ X, F.NiceN (p.n + 1) X (U.R X)
  Rbd : ∀ X, F.BdP p.n X (U.R X) (r X)
  rsum : ∀ Λ : Finset Blk, (∀ x ∈ Λ, x.lev = 0) → ∀ y,
    ∑ X ∈ Λ.powerset.filter (fun X => y ∈ X), ((L : ℝ) ^ 5) ^ X.card * r X ≤ p.κR

  cou : CouHyp F 0 P ζ p.S δ
  nC : ∀ x, |(D true).C x - (D false).C x| ≤ p.B * δ
  nCs : ∀ x, |((D true).C 0 - (D true).C x) - ((D false).C 0 - (D false).C x)| ≤ p.B * δ * ‖x‖ ^ 2
  nCp : ∀ x, |(D true).Cp x - (D false).Cp x| ≤ p.B * δ
  nCps : ∀ x, |((D true).Cp 0 - (D true).Cp x) - ((D false).Cp 0 - (D false).Cp x)| ≤ p.B * δ * ‖x‖ ^ 2

variable {E : FSp F} {T : Crd E} {p : Par} {r : Finset Blk → ℝ} {Ω : Type} [MeasurableSpace Ω]
  {P : Measure Ω} {ζ : Bool → Ω → 𝔽} {U : Ust 𝔽} {D : Bool → Cov} {δ K_S : ℝ}

lemma Good.A0 {g₀ A g μ c : ℝ} (hg₀ : 0 < g₀) (h : Good g₀ A g μ c) : 0 ≤ g ∧ |g| ≤ A := by
  have h1 := h.lo; have h2 := h.hi
  exact ⟨by linarith, by rw [abs_of_nonneg (by linarith)]; exact h2⟩

lemma near_of {g μ c g' μ' c' δ M : ℝ} (hδ : 0 ≤ δ) (hg : Cl δ M g g') (hμ : Cl δ M μ μ') (hc : Cl δ M c c') :
    Near ((M + 100 * (M ^ 2 + M ^ 3)) * δ) g μ c g' μ' c' := by
  have hM := hg.nn
  have h1 := (hg.cmul hδ 6).mul hc
  have h2 := hμ.sub h1
  have h3 := ((hg.cmul hδ 3).mul (hc.mul hc)).sub (hμ.mul hc)
  have e6 : |(6 : ℝ)| = 6 := abs_of_pos (by norm_num)
  have e3 : |(3 : ℝ)| = 3 := abs_of_pos (by norm_num)
  rw [e6] at h2
  rw [e3] at h3
  have p2 : 0 ≤ M ^ 2 := by positivity
  have p3 : 0 ≤ M ^ 3 := by positivity
  refine ⟨hg.d.trans (mul_le_mul_of_nonneg_right (by nlinarith) hδ),
    h2.d.trans (mul_le_mul_of_nonneg_right (by nlinarith) hδ), ?_⟩
  have e1 : 3 * g * c ^ 2 - μ * c = 3 * g * (c * c) - μ * c := by ring
  have e2 : 3 * g' * c' ^ 2 - μ' * c' = 3 * g' * (c' * c') - μ' * c' := by ring
  rw [e1, e2]
  exact h3.d.trans (mul_le_mul_of_nonneg_right (by nlinarith) hδ)

namespace StepHyp

variable (h : StepHyp E T p r P ζ U D δ)

include h

lemma clC (hp : p.Ok E K_S) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (x : E3) :
    Cl δ (1 + p.B) ((D true).C x) ((D false).C x) :=
  ⟨((h.ok true).C_le x).trans (by linarith), ((h.ok false).C_le x).trans (by linarith),
    (h.nC x).trans (mul_le_mul_of_nonneg_right (by linarith) hδ)⟩

lemma clCp (hp : p.Ok E K_S) (hδ : 0 ≤ δ) (x : E3) : Cl δ (1 + p.B) ((D true).Cp x) ((D false).Cp x) :=
  ⟨(h.Cp_le true x).trans (by linarith), (h.Cp_le false x).trans (by linarith),
    (h.nCp x).trans (mul_le_mul_of_nonneg_right (by linarith) hδ)⟩

lemma gμ (hp : p.Ok E K_S) : |U.g| ≤ p.B ∧ |U.μ| ≤ p.B + 6 * p.B * p.B := by
  obtain ⟨h1, h2⟩ := Good.A0 hp.g0 (h.good0 false)
  have h3 := h2.trans hp.AB
  refine ⟨h3, ?_⟩
  have h4 := (h.good0 false).c2.trans hp.AB
  have h5 := (h.ok false).C_le 0
  have h6 : |6 * U.g * (D false).C 0| ≤ 6 * p.B * p.B := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact mul_le_mul (by linarith) h5 (abs_nonneg _) (by have := hp.B0; positivity)
  have h7 : U.μ = (U.μ - 6 * U.g * (D false).C 0) + 6 * U.g * (D false).C 0 := by ring
  rw [h7]; exact (abs_add_le _ _).trans (add_le_add h4 h6)

end StepHyp

end

end Flow

end ConformalPhi4
