/- The infrared limit at fixed ultraviolet length. See `theoremFLimitFamily_of_BMS`. -/
import ConformalPhi4.BMSVolumeData

open Filter Topology Set
namespace ConformalPhi4.Flow.FC
open BMS

-- Combine the critical family with the uniform bounds on the stopping rule.
theorem theoremFDataFamily_of_BMS : BMSEstimates → TheoremFDataFamily := by
  intro H ρ
  obtain ⟨N,P,hcrit⟩ := criticalFamily_of_BMS H ρ
  obtain ⟨B⟩ := P.thresholds
  obtain ⟨w,hw⟩ := B.weights
  obtain ⟨ε₀,h₀,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hcrit.and hw)
  refine ⟨ε₀,h₀,fun ε hε => ?_⟩
  obtain ⟨⟨S,J,hn,g₁,g₂,μc,h₁,h₂,hg⟩,ready⟩ := hs hε
  refine ⟨g₁,g₂,μc,h₁,h₂,fun g h a ha => ?_⟩
  exact ready.hasData ⟨S,J,hn,g,μc g,hg g h⟩ ha

-- Remove the infrared cutoff assuming the one-step estimates.
theorem theoremFLimitFamily_of_BMS : BMSEstimates → TheoremFLimitFamily :=
  fun H => theoremFLimitFamily_of_data (theoremFDataFamily_of_BMS H)

end ConformalPhi4.Flow.FC
