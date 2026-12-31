import Test262FunctionNameAssignmentChecks

/-! The proof uses the same table for all three independent iterator walks. A bad expectation at any site or in any iteration rejects the program. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

def loop (body : Body) (xs : List Sample) := FunctionNameFor.checkAll (accepted body) xs

def check (p : Program) : Bool :=
  loop p.steps.bodies p.entries && loop (fun _ => [p.variables]) p.entries &&
    loop (fun _ => [p.lexicals]) p.entries

def Verified (p : Program) :=
  Symbols ∧ emptyGlobal.declare (.script false) globalKey .variable = some (global .undef) ∧
    Checked (Executed p.steps.bodies) p.entries ∧
    Checked (Executed (fun _ => [p.variables])) p.entries ∧
    Checked (Executed (fun _ => [p.lexicals])) p.entries

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨prev,l⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,v⟩ := Bool.and_eq_true_iff.mp prev
  exact ⟨fresh,declared,checked executed a,checked executed v,checked executed l⟩

end JsProof.Test262.FunctionNameAssignment
