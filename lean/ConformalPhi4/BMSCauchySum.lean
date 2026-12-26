/- Cauchy sum in the renormalization group. See `cauchy_line_lipschitz_sum`. -/
import ConformalPhi4.PremiseCauchy
import Mathlib.Analysis.Calculus.FDeriv.WithLp

open scoped ENNReal

namespace ConformalPhi4.BMS

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι]

theorem cauchy_line_lipschitz_sum {f : V → ι → ℂ} {u v : V} {M : ℝ}
    (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4)
    (hf : ∀ i : ι, DifferentiableOn ℂ (fun z : ℂ => f (u + z • (v - u)) i)
      {z : ℂ | ‖u + z • (v - u)‖ < 1})
    (hM : ∀ w : V, ‖w‖ ≤ 1 → ∑ i : ι, ‖f w i‖ ≤ M) :
    ∑ i : ι, ‖f v i - f u i‖ ≤ 4 * M * ‖v - u‖ := by
  let F : V → PiLp 1 (fun _ : ι => ℂ) := fun w => WithLp.toLp 1 (f w)
  have hF : DifferentiableOn ℂ (fun z : ℂ => F (u + z • (v - u)))
      {z : ℂ | ‖u + z • (v - u)‖ < 1} :=
    (differentiableOn_piLp 1).2 hf
  have hB (w : V) (hw : ‖w‖ ≤ 1) : ‖F w‖ ≤ M := by
    rw [PiLp.norm_eq_of_L1]
    exact hM w hw
  have h := cauchy_line_lipschitz hu hv hF hB
  rw [PiLp.norm_eq_of_L1] at h
  exact h

end ConformalPhi4.BMS
