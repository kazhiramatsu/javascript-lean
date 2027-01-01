import FlowSpecs
import JFlowFinally
import Test262Reflexivity

/-! A source-bound overlap regression. The machine and the repaired
execution rules share the same throw payload, and each preserves its
own incoming state. There is no general conversion of heaps here. -/
namespace JsProof.JSCert.FlowBridge
open JsProof.Flow Typed
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 8000000

def exampleText := "export function go(){try{throw true}finally{throw false}}"

def throwBlock (b : Bool) := Flow.Stmt.block [.raise (.lit (Flow.flag b))]
def throwsTwice := Flow.Stmt.cleanup (throwBlock true) (throwBlock false)
def exampleModule : Flow.Module := [⟨"go",[],true,[throwsTwice]⟩]

theorem source : Flow.parse exampleText = .ok exampleModule := by kernel_rfl

theorem block_throws (m : Flow.Module) (sys : Machine) (w : World) (b : Bool) :
    Runs sys (exec m (throwBlock b)) w (.error (.throwValue (Flow.flag b))) w :=
  .read (.write (.read (.write .done)))

theorem throw_twice (m : Flow.Module) (sys : Machine) (w : World) :
    Runs sys (exec m throwsTwice) w (.error (.throwValue (Flow.flag false))) w :=
  (block_throws m sys w true).cleanup (block_throws m sys w false)

theorem bound_throw (w : World) :
    Runs (system exampleModule) (call exampleModule "go" []) w
      (.error (.throwValue (Flow.flag false))) w := by
  apply Runs.send_iff.mpr
  refine ⟨trivial,?_⟩
  let start : World := ⟨w.heap,[[]],.undef⟩
  have body := throw_twice exampleModule (system exampleModule) start
  have list : Runs (system exampleModule) (execList exampleModule [throwsTwice])
      start (.error (.throwValue (Flow.flag false))) start := by
    rw [execList,Act.bind]
    exact body.bind .done
  have finish : Runs (system exampleModule) (Act.finishCall (execList exampleModule [throwsTwice]))
      start (.error (.throwValue (Flow.flag false))) start := by
    unfold Act.finishCall
    exact list.bind .done
  change Runs _ (Act.enter [] .undef _) _ _ _
  unfold Act.enter
  apply Runs.read
  apply Runs.write
  exact finish.bind (.read (.write .done))

theorem three_way (cfg : Concrete.Input) (s : Typed.State) (c : Typed.Context)
    (w : World) (ok : s.val.ok = true) :
    Flow.parse exampleText = .ok exampleModule ∧
    ∃ (b : Bool) (o : Typed.Outcome),
      Execution.Derives cfg (.stat s c ReferenceTry.program o) ∧
      o.val = Concrete.T.node "out_ter" [s.val, Concrete.result "throw" (Concrete.flag b)] ∧
      Runs (system exampleModule) (call exampleModule "go" []) w
        (.error (.throwValue (Flow.flag b))) w ∧
      (∃ n k, Test262.TryFlow.Execution undef
        (action (system exampleModule) n (exec exampleModule (throwBlock true))) none
        (some (action (system exampleModule) k (exec exampleModule (throwBlock false)))) w
        (.thrown (.js (Flow.flag b)),w)) ∧
      b = false := by
  refine ⟨source,false,_,Execution.throwsFalse cfg s c ok,ReferenceTry.rawOut s ok false,
    bound_throw w,?_,rfl⟩
  exact (cleanup_iff (sys := system exampleModule)
    (z := .error (.throwValue (Flow.flag false)))
    (p := exec exampleModule (throwBlock true)) (f := exec exampleModule (throwBlock false))).mp
    (throw_twice exampleModule (system exampleModule).erase w)

end JsProof.JSCert.FlowBridge
