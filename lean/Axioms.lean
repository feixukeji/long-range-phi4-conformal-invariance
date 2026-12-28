/- Check every project declaration, then print the dependencies of the cited results. -/
import ConformalPhi4
import Lean.Util.CollectAxioms

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut declarations := 0
  let mut theorems := 0
  let mut violations := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`ConformalPhi4).isPrefixOf mod do continue
    modules := modules + 1
    for decl in env.header.moduleData[i]!.constNames do
      declarations := declarations + 1
      if let some (.thmInfo _) := env.find? decl then
        theorems := theorems + 1
      for ax in ← collectAxioms decl do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          violations := violations + 1
          logError m!"{mod}: {decl} depends on {ax}"
  if theorems == 0 then throwError "Empty audit"
  IO.println s!"Modules {modules}, declarations {declarations}, theorems {theorems}, violations {violations}"

open ConformalPhi4

#check ConformalPhi4.main
#print axioms ConformalPhi4.main
#print axioms BMS.bmsEstimatesOrder_nine_iff
#print axioms Flow.FC.theoremDWardFamily_of_BMS
#print axioms Flow.FC.theoremDPointFamily_of_BMS
#print axioms Limit.WardCase.schwartz
#print axioms Flow.FC.pointCases
#print axioms Flow.FC.theoremUVFamily_of_BMS
#print axioms Flow.FC.main_of_parts
#print axioms mobius_covariance
#print axioms Flow.Bulk.lemma_15_6
#print axioms Flow.Bulk.prop_15_5
#print axioms Flow.Bulk.lemma_15_7
#print axioms Flow.Dat.lemma_14_2_b
#print axioms Flow.Bulk.lemma_15_7_lim
#print axioms Cov141.lemma_14_1_a
#print axioms Cov141.lemma_14_1_b
#print axioms Cov141.lemma_14_1_b_pos
#print axioms Cov141.lemma_14_1_c0
#print axioms Cov141.lemma_14_1_c2
#print axioms Cov141.lemma_14_1_d0
#print axioms Cov141.lemma_14_1_d2
#print axioms BMS.lemma_14_3
#print axioms Ward1.ward_cut
#print axioms Ward1.DD_conf
#print axioms ConformalPhi4.Flow.Bulk.lemma_9_7_b
#print axioms ConformalPhi4.Flow.FC.lemma_9_7_b_sm
#print axioms ConformalPhi4.Flow.FC.theoremFDataFamily_of_BMS
#print axioms ConformalPhi4.Flow.FC.theoremFLimitFamily_of_BMS
