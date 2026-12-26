import Instance

/- For partial reports only. No module certificate can be issued for this goal. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

open JsProof
namespace Checked

elab "selectedIndex%" : term => do
  let some i := (← IO.FS.readFile "index.txt").toNat? | throwError "expected index"
  return Lean.toExpr i

def index : Nat := selectedIndex%

theorem individual : ∃ (p : Program) (f : JsProof.Function) (t : Ticket),
    Bound file source spec p ∧ atIndex p index = some f ∧ tickets = [t] ∧ Claim p f t := by
  refine ⟨program, _, _, binding, rfl, rfl, ?_⟩
  checkTicket

end Checked

#print axioms Checked.binding
#print axioms Checked.individual
#eval Checked.echo
