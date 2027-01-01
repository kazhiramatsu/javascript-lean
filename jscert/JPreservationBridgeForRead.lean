import JPreservationBridgeForRun

/-! The recovery function is partial. A selected plan carries evidence
    that the entire parsed statement is its exact modern image. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open JsProof.Test262.Completions.Flow (Statement)
open JsProof.Test262.Runtime (Lexeme)
open Total.Heap
open JsProof.Test262.Completions.Flow (evaluate Listed)
open JsProof.Test262.Completions (Assertion Observation World)

open JsProof.Test262.Completions (Completion Exit Event returned)
open JsProof.Test262.Completions.Flow (driver)
open Series (Plan)
variable {cfg : Input} {st : St} {cx : Ctx}
open Posted (Jump)
open Statements (Component Grammar Law Linked)
open Switch (Exact)
open JsProof.Test262.Completions.Flow (evaluation_grows)
open Cases

def read : (s : Statement) → Option (Image (fun x : PlanFor => x.component.statement) s)
  | .loop .none (.literal v) .none b => do
    let g ← constant v
    let body ← segment b
    if ok : g.val.value.test = true → body.val.mark.mode = .stop then
      return ⟨⟨g.val,body.val,ok⟩,by
        conv => lhs; rw [g.property,body.property]
        rfl⟩
    else none
  | _ => none

def grammar : Grammar PlanFor := ⟨PlanFor.component,read⟩

def complete := DefaultCases.complete.merge grammar.fragment
def allAgreement := complete.classify

theorem complete_sound (bridge : Projects (Execution.Derives cfg)) : complete.Sound cfg :=
  Fragment.Sound.merge (DefaultCases.complete_sound bridge)
    (Grammar.sound (g := grammar) bridge (fun p => p.law bridge))

theorem prior_unchanged {strict : Bool} {a : Assertion} {b : Bool}
    (found : DefaultCases.allAgreement strict a = some b) : allAgreement strict a = some b := by
  unfold DefaultCases.allAgreement at found
  simp only [allAgreement,complete,Fragment.merge,found]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Counted
