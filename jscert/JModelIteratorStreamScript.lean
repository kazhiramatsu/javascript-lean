import JModelCommandFile
import Test262IteratorStream

/-! The entry realm depends on script mode. Every command, including
argument evaluation and the comparator, receives the previous store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorStreamScript
open Test262 Commands
open IteratorStream
variable {h z : IteratorStream.State} {xs : List Cmd} {strict : Bool} {src : String} {helper : Bool}

theorem single : Implements IteratorStream.run (fun s x t => IteratorStream.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorStream.run h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .nil
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | next hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .next hit tail

theorem at_assignment {xs ys} {how name expr}
    (tr : Trace IteratorStream.run h (xs ++ .assign how name expr :: ys) z) :
    ∃ s t, Trace IteratorStream.run h xs s ∧ Assigned s t how name expr ∧
      Trace IteratorStream.run t ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp tr
  exact ⟨s,t,before,assign_iff.mp hit,after⟩

theorem at_comparison {xs ys} {flag e expected}
    (tr : Trace IteratorStream.run h (xs ++ .compare flag e expected :: ys) z) :
    ∃ s t, Trace IteratorStream.run h xs s ∧ Compared s t flag e expected ∧
      Trace IteratorStream.run t ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp tr
  exact ⟨s,t,before,compare_iff.mp hit,after⟩

def Script (helper strict : Bool) := File lexAll parse (fun _ => some (startState strict))
  IteratorStream.Program.body IteratorStream.run (fun p => p.helper = helper) strict

theorem file : IteratorStream.Pass helper strict src ↔ Script helper strict src := by
  rw [Script,file_iff]
  constructor
  · rintro ⟨ts,p,read,parsed,matchHelper,t,ran⟩
    exact ⟨ts,p,read,parsed,matchHelper,_,t,rfl,sequence_iff.mp ran⟩
  · rintro ⟨ts,p,read,parsed,matchHelper,w,t,seed,trace⟩
    cases seed
    exact ⟨ts,p,read,parsed,matchHelper,t,sequence_iff.mpr trace⟩

end JsProof.JSCert.Registered.IteratorStreamScript
