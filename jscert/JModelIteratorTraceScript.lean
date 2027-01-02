import JModelCommandProfiles
import Test262IteratorTrace

/-! Expose the receiver heap and the exact completion of an observed call.
The field read after an iterator action preserves that action's heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTraceScript
open Test262 Commands
open IteratorTrace
variable {h z : IteratorTrace.State} {xs : List Command} {strict : Bool} {src : String}

theorem single : Implements IteratorTrace.run (fun s x t => IteratorTrace.Step s t x) :=
  step_iff

theorem sequence_iff : Steps h xs z ↔ Trace IteratorTrace.run h xs z := by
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

def observed (p : IteratorTrace.Program) :=
  p.body.any (fun cmd => match cmd with | .observe .. | .same .. => true | _ => false) = true

theorem parsed_observation {tokens p} (accept : parse tokens = some p) : observed p := by
  unfold parse at accept
  obtain ⟨cmds,_,rest⟩ := GeneratorMeta.unpack accept
  obtain ⟨_,guarded,last⟩ := GeneratorMeta.unpack rest
  cases last
  exact GeneratorMeta.guarded guarded

theorem at_observation {xs ys e expected}
    (tr : Trace IteratorTrace.run h (xs ++ .observe e expected :: ys) z) :
    ∃ s t exit, Trace IteratorTrace.run h xs s ∧ Evaluated s.heap e (exit,t.heap) ∧
      found t.heap expected exit = true ∧ Trace IteratorTrace.run t ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp tr
  obtain ⟨exit,evaluated,ok⟩ := observe_iff.mp hit
  exact ⟨s,t,exit,before,evaluated,ok,after⟩

theorem at_read {xs ys x f v}
    (tr : Trace IteratorTrace.run h (xs ++ .same x f v :: ys) z) :
    ∃ s, Trace IteratorTrace.run h xs s ∧ read s.heap x f = some (.primitive v) ∧
      Trace IteratorTrace.run s ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp tr
  obtain ⟨result,rfl⟩ := same_iff.mp hit
  exact ⟨_,before,result,after⟩

def Script := File lexAll parse (fun _ => some ({} : IteratorTrace.State))
  IteratorTrace.Program.body IteratorTrace.run observed

theorem file : IteratorTrace.Pass strict src ↔ Script strict src :=
  fresh_file (rel := Steps) (items := IteratorTrace.Program.body) parsed_observation sequence_iff

end JsProof.JSCert.Registered.IteratorTraceScript
