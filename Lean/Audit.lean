import SPR
import Lean.Util.CollectAxioms
import Lean.PrivateName

#check SPR.N10.Direct.counterexample
#print axioms SPR.N10.Direct.counterexample
#check SPR.N10.Direct.not_P
#print axioms SPR.N10.Direct.not_P
#check SPR.General.Direct.counterexample
#print axioms SPR.General.Direct.counterexample
#check SPR.General.Direct.not_P
#print axioms SPR.General.Direct.not_P
#check SPR.General.Direct.uniformWideSynthesis
#print axioms SPR.General.Direct.uniformWideSynthesis
#check SPR.General.LowerCertificate.next
#print axioms SPR.General.LowerCertificate.next
#check SPR.General.rational_counterexample_of_failure
#print axioms SPR.General.rational_counterexample_of_failure
#check SPR.N10.lower_seed
#print axioms SPR.N10.lower_seed
#check SPR.N10.full_column_rank
#print axioms SPR.N10.full_column_rank
#check SPR.N10.positive_dependence
#print axioms SPR.N10.positive_dependence
#check SPR.N10.rational_positive_dependence
#print axioms SPR.N10.rational_positive_dependence
#check SPR.N10.actualVertex_injective
#print axioms SPR.N10.actualVertex_injective
#check SPR.N10.frequency_sq
#print axioms SPR.N10.frequency_sq


set_option maxHeartbeats 0 in
-- The imported proof graph contains both public results and private helper proofs.
run_cmd do
  let env ← Lean.getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if (`SPR).isPrefixOf (Lean.privateToUserName name) && info.isTheorem then
      for axiomName in (← Lean.collectAxioms name) do
        unless allowed.contains axiomName do
          throwError "Unexpected axiom {axiomName} in {name}"
      checked := checked + 1
  Lean.logInfo m!"SPR axiom audit passed for {checked} theorems."
