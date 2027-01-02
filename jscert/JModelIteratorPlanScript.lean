import JModelCommandFile
import Test262IteratorPlan

/-! A reachable observation can be located even in a sequence with
several identical probes. Counter reads and writes before it are retained. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorPlanScript
open Test262 Commands
open IteratorPlan
variable {h z : IteratorPlan.State} {xs : List Command} {strict : Bool} {src : String}

theorem single : Implements IteratorPlan.run (fun s x t => IteratorPlan.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorPlan.run h xs z := by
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

def observed (p : IteratorPlan.Program) :=
  p.body.any (fun cmd => match cmd with | .observe .. => true | _ => false) = true

theorem parsed_observation {tokens p} (accept : parse tokens = some p) : observed p := by
  unfold parse at accept
  obtain ⟨cmds,_,rest⟩ := GeneratorMeta.unpack accept
  obtain ⟨_,guarded,last⟩ := GeneratorMeta.unpack rest
  cases last
  exact GeneratorMeta.guarded guarded

theorem at_probe {xs ys} {probe expected}
    (tr : Trace IteratorPlan.run h (xs ++ .observe probe expected :: ys) z) :
    ∃ s t, Trace IteratorPlan.run h xs s ∧ Observed s probe expected t ∧ Trace IteratorPlan.run t ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp tr
  exact ⟨s,t,before,observe_iff.mp hit,after⟩

def Script := File lexAll parse (fun _ => some ({} : IteratorPlan.State))
  IteratorPlan.Program.body IteratorPlan.run observed

theorem file : IteratorPlan.Pass strict src ↔ Script strict src := by
  rw [Script,file_iff]
  constructor
  · rintro ⟨ts,p,t,read,parsed,ran⟩
    exact ⟨ts,p,read,parsed,parsed_observation parsed,{},t,rfl,sequence_iff.mp ran⟩
  · rintro ⟨ts,p,read,parsed,_,w,t,seed,trace⟩
    cases seed
    exact ⟨ts,p,t,read,parsed,sequence_iff.mpr trace⟩

end JsProof.JSCert.Registered.IteratorPlanScript
