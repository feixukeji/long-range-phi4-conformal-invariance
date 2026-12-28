import ConformalPhi4.TheoremDPoint
import ConformalPhi4.UV.Main
import ConformalPhi4.UV.Marked.Result

namespace ConformalPhi4

/-- Theorem 1.1. The point estimates apply to the very same reference law
chosen in the ultraviolet comparison, before the mollifier is specified. -/
theorem main : BMS.BMSEstimatesOrder 9 → BMS.BMSEstimatesOrder 10 → MainStatement :=
  fun h9 h10 =>
    Flow.FC.main_of_parts Flow.FC.pointCases (Flow.FC.theoremUVFamily_of_BMS h9 h10)

end ConformalPhi4
