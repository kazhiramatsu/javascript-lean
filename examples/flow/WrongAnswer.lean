import FlowLinkedInput

/-!
The helper now explicitly permits zero and specifies the resulting
error. The public postcondition still promises success on every input.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace UserProof
open JsProof.Flow JsProof.Flow.Conditions JsProof.JSCert.FlowBridge

def actual (d : Int) : Reply :=
  if d = 0 then .error .rangeError else .ok (big (Int.tdiv 12 d))

def specs : List CallPolicy.Unary := [
  ⟨"normalized",fun _ => true,fun _ => .ok (big 12),0,rfl⟩,
  ⟨"divide",fun _ => true,actual,0,rfl⟩]

def contracts := CallPolicy.Unary.contracts specs
def entry := 1
def issue := Issue.postcondition

theorem counterexample : Counterexample FlowInput.program contracts entry issue := by
  apply CallPolicy.Unary.dispute specs FlowLinkedInput.supported (fun _ => 0) 0 rfl
  refine ⟨rfl,rfl,⟨0,rfl,rfl⟩,?_⟩
  intro post
  have mismatch := post.2 0 rfl rfl
  cases mismatch

end UserProof
