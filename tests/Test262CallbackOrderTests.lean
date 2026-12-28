import Test262CallbackOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.CallbackOrder.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false




set_option exponentiation.threshold 4096

def demo (first second expected : String) :=
  "var __arr=[9,1,6,6,4];__arr.sort(function(x,y){" ++
  "if(x>y){return " ++ first ++ ";}if(x<y){return " ++ second ++ ";}if(x==y){return 0;}});" ++
  "if(__arr.toString()!==[" ++ expected ++ "].toString()){" ++
  "throw new Test262Error('bad'+__arr.toString());}"

theorem sorted : accepted (demo "-1" "1" "9,6,6,4,1") = true := by kernel_rfl
theorem multiplicity : accepted (demo "-1" "1" "9,6,4,4,1") = false := by kernel_rfl
theorem wrong_branch : accepted (demo "1" "-1" "9,6,6,4,1") = false := by kernel_rfl
theorem line_after_return : accepted (demo "\n-1" "1" "9,6,6,4,1") = false := by kernel_rfl

theorem zero_signs :
    branch Values.Number.negZero Values.Number.posZero = some .zero := by kernel_rfl

theorem unordered :
    branch .nan (.ofInt 0) = none ∧ descending (.primitive (.number .nan)) = none :=
  ⟨rfl,rfl⟩

end JsProof.Test262.CallbackOrder.Tests

#print axioms JsProof.Test262.CallbackOrder.Sign
#print axioms JsProof.Test262.CallbackOrder.Sign.value
#print axioms JsProof.Test262.CallbackOrder.branch
#print axioms JsProof.Test262.CallbackOrder.descending
#print axioms JsProof.Test262.CallbackOrder.body
#print axioms JsProof.Test262.CallbackOrder.compare
#print axioms JsProof.Test262.CallbackOrder.arguments
#print axioms JsProof.Test262.CallbackOrder.key_input
#print axioms JsProof.Test262.CallbackOrder.Signs
#print axioms JsProof.Test262.CallbackOrder.below
#print axioms JsProof.Test262.CallbackOrder.tied
#print axioms JsProof.Test262.CallbackOrder.sign
#print axioms JsProof.Test262.CallbackOrder.Schedule
#print axioms JsProof.Test262.CallbackOrder.Admitted
#print axioms JsProof.Test262.CallbackOrder.execute
#print axioms JsProof.Test262.CallbackOrder.Correct
#print axioms JsProof.Test262.CallbackOrder.consistent
#print axioms JsProof.Test262.CallbackOrder.Guaranteed
#print axioms JsProof.Test262.CallbackOrder.guarantee_iff
#print axioms JsProof.Test262.CallbackOrder.base
#print axioms JsProof.Test262.CallbackOrder.method
#print axioms JsProof.Test262.CallbackOrder.callback
#print axioms JsProof.Test262.CallbackOrder.elements
#print axioms JsProof.Test262.CallbackOrder.slots
#print axioms JsProof.Test262.CallbackOrder.literal
#print axioms JsProof.Test262.CallbackOrder.literal_heap
#print axioms JsProof.Test262.CallbackOrder.Setup
#print axioms JsProof.Test262.CallbackOrder.setup
#print axioms JsProof.Test262.CallbackOrder.Setup.request
#print axioms JsProof.Test262.CallbackOrder.Setup.ops
#print axioms JsProof.Test262.CallbackOrder.bound
#print axioms JsProof.Test262.CallbackOrder.prepared
#print axioms JsProof.Test262.CallbackOrder.mutate
#print axioms JsProof.Test262.CallbackOrder.Wrote
#print axioms JsProof.Test262.CallbackOrder.mutate_iff
#print axioms JsProof.Test262.CallbackOrder.Wrote.invoke
#print axioms JsProof.Test262.CallbackOrder.Wrote.result
#print axioms JsProof.Test262.CallbackOrder.cells
#print axioms JsProof.Test262.CallbackOrder.stored
#print axioms JsProof.Test262.CallbackOrder.cell_at
#print axioms JsProof.Test262.CallbackOrder.retained
#print axioms JsProof.Test262.CallbackOrder.dispatch
#print axioms JsProof.Test262.CallbackOrder.toText
#print axioms JsProof.Test262.CallbackOrder.rendered
#print axioms JsProof.Test262.CallbackOrder.Program
#print axioms JsProof.Test262.CallbackOrder.assess
#print axioms JsProof.Test262.CallbackOrder.check
#print axioms JsProof.Test262.CallbackOrder.Observed
#print axioms JsProof.Test262.CallbackOrder.check_iff
#print axioms JsProof.Test262.CallbackOrder.piece
#print axioms JsProof.Test262.CallbackOrder.scan
#print axioms JsProof.Test262.CallbackOrder.lex
#print axioms JsProof.Test262.CallbackOrder.Read.list
#print axioms JsProof.Test262.CallbackOrder.Read.array
#print axioms JsProof.Test262.CallbackOrder.Read.condition
#print axioms JsProof.Test262.CallbackOrder.Read.display
#print axioms JsProof.Test262.CallbackOrder.Read.script
#print axioms JsProof.Test262.CallbackOrder.parse
#print axioms JsProof.Test262.CallbackOrder.parse_iff
#print axioms JsProof.Test262.CallbackOrder.Pass
#print axioms JsProof.Test262.CallbackOrder.pass_both
#print axioms JsProof.Test262.CallbackOrder.replay
#print axioms JsProof.Test262.CallbackOrder.Pass.after
#print axioms JsProof.Test262.CallbackOrder.Pass.rendered
#print axioms JsProof.Test262.CallbackOrder.Tests.sorted
#print axioms JsProof.Test262.CallbackOrder.Tests.multiplicity
#print axioms JsProof.Test262.CallbackOrder.Tests.wrong_branch
#print axioms JsProof.Test262.CallbackOrder.Tests.line_after_return
#print axioms JsProof.Test262.CallbackOrder.Tests.zero_signs
#print axioms JsProof.Test262.CallbackOrder.Tests.unordered
