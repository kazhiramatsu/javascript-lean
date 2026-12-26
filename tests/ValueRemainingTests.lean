import ValueRemaining
import ValueModel

set_option backward.match.sparseCases false
namespace JsProof.Values.RemainingTests

theorem terminal (s : Interpreter A V) (o : Output V) :
    s.remaining (.resume o []) = (o, 0) ∧ drive s 0 (.resume o []) = some o := ⟨rfl, rfl⟩

-- The left operand has just been evaluated. The right lookup reaches a
-- prototype boundary, which survives the outer negation.
def paused : State Atom Datum :=
  .resume (.ret (.flag true) true false) [.logical .andOp (.leaf (.unit false 0)), .neg]

theorem in_flight :
    let s := concrete (.text [])
    s.remaining paused = (.prototype (.index 0), 3) ∧
    drive s 2 paused = none ∧ drive s 3 paused = some (.prototype (.index 0)) := by
  decide +kernel

theorem abrupt (s : Interpreter A V) (a b : Tree A) :
    s.remaining (.resume .typeError [.branch a b, .logical .coalesce a, .neg]) =
      (.typeError, 3) := rfl

end JsProof.Values.RemainingTests

#print axioms JsProof.Values.Interpreter.finishFrames
#print axioms JsProof.Values.Interpreter.remaining
#print axioms JsProof.Values.remaining_entry
#print axioms JsProof.Values.finishFrames_ticks
#print axioms JsProof.Values.remaining_ticks
#print axioms JsProof.Values.ticks_remaining_iff
#print axioms JsProof.Values.Ticks.remaining
#print axioms JsProof.Values.Step.remaining
#print axioms JsProof.Values.Ticks.minimal_to
#print axioms JsProof.Values.stack_cost_iff
#print axioms JsProof.Values.drive_remaining_iff
#print axioms JsProof.Values.remaining_none_iff
#print axioms JsProof.Values.RemainingTests.terminal
#print axioms JsProof.Values.RemainingTests.in_flight
#print axioms JsProof.Values.RemainingTests.abrupt
