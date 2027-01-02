import FlowLinkedInput

/-!
At zero the public result really is the promised RangeError. The private
helper nevertheless receives zero. Only the proposed input is supplied
here. The compiled row proves the violation without an inspection limit.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace UserProof
open JsProof.Flow JsProof.Flow.Conditions JsProof.JSCert.FlowBridge

def publicResult (x : Int) : Reply :=
  if x = 0 then .error .rangeError else .ok (big 12)

def specs : List CallPolicy.Unary := [
  ⟨"normalized",fun _ => true,publicResult,0,rfl⟩,
  ⟨"divide",fun d => decide (d ≠ 0),fun d => .ok (big (Int.tdiv 12 d)),1,rfl⟩]

def contracts := CallPolicy.Unary.contracts specs
def entry := 1
def issue := Issue.precondition

theorem erased (s : World) :
    Runs (system FlowInput.program) (entryCall entry .undef [big 0]) s (publicResult 0) s :=
  Assembly.execution (i := 0) (input := fun _ => 0) (vs := [big 0])
    FlowLinkedInput.supported rfl s .undef []

theorem counterexample : Counterexample FlowInput.program contracts entry issue := by
  apply CallPolicy.Unary.dispute specs FlowLinkedInput.supported (fun _ => 0) 0 rfl
  refine ⟨rfl,rfl,⟨0,rfl,rfl⟩,?_⟩
  intro legal
  obtain ⟨_,⟨_,d,same,nz⟩,_⟩ := legal
  cases same
  cases nz

end UserProof
