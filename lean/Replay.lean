import Instance

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open JsProof
namespace Checked

theorem module_claims : FromSource file source spec tickets := by
  refine ⟨program, binding, ?_⟩
  repeat' first | apply Inventory.nil | apply Inventory.cons
  all_goals checkTicket

theorem file_result :
    if allProved tickets then Verified file source spec else ¬ Verified file source spec := by
  split
  · exact (file_iff module_claims).mpr (by assumption)
  · exact fun h => (by assumption : ¬ allProved tickets = true) ((file_iff module_claims).mp h)

end Checked

#print axioms Checked.binding
#print axioms Checked.module_claims
#print axioms Checked.file_result
#eval Checked.echo
