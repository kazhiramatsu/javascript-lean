import FlowClassLinearGuard
import FlowClassStringCreationInvoke
import FlowClassBoxing
import FlowClassStringMutationSource
import Test262StringGate

/-! Separate the identity of the intrinsic from the brand of a wrapper object. The role is attached only after reading the slot in the result heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringGate.GateFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect machine insist expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (V Code)
open StringCreation (initial boxes)
open StringCreation.CreationFlow (call call_iff)

def wrapperAt (i : ObjectId) : Code Resolved :=
  .read fun h =>
    insist (decide (i ≠ 35 ∧ StringMutation.stringSlot h i = true)) <|
      .done ⟨.wrapper,.object i,h⟩

theorem wrapper_iff {i h r t} :
    Runs machine (wrapperAt i) h r t ↔ i ≠ 35 ∧ StringMutation.stringSlot h i = true ∧
      r = ⟨.wrapper,.object i,h⟩ ∧ t = h := by
  rw [wrapperAt,Runs.read_iff,Flow.Linear.insisting]
  constructor
  · rintro ⟨guard,done⟩
    cases done
    obtain ⟨a,b⟩ := of_decide_eq_true guard
    exact ⟨a,b,rfl,rfl⟩
  rintro ⟨a,b,rfl,rfl⟩
  exact ⟨decide_eq_true ⟨a,b⟩,.done⟩

def origin : Origin → Code Resolved
  | .intrinsic =>
    (StringMutation.MutationFlow.resolve .string).bind fun fn =>
      insist (decide (fn = .object 35)) <| .read fun h => .done ⟨.function,fn,h⟩
  | .string false s =>
    (call ⟨false,arg s⟩).bind fun
      | .normal (.primitive (.text v)) => .read fun h => .done ⟨.primitive,.primitive (.text v),h⟩
      | _ => .blocked "expected a string value"
  | .string true s =>
    (call ⟨true,arg s⟩).bind fun
      | .normal (.object i) => wrapperAt i
      | _ => .blocked "expected a String object"
  | .object s =>
    (Flow.ObjectWrapper.compile boxes .construct (.primitive (.text s))).bind fun
      | (.normal i,_) => wrapperAt i
      | _ => .blocked "expected a string wrapper"

end JsProof.Test262.StringGate.GateFlow
