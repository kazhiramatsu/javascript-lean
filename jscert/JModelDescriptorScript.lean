import JModelCommandFile
import Test262DescriptorView

/-! Descriptor checks carry the entire store between effects. In
particular, an expected TypeError leaves the exact store that later
assertions inspect, even if a descriptor operation made partial changes. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.DescriptorScript
open Test262 Commands
open DescriptorScripts
variable {h z : DescriptorScripts.Store} {xs : List Statement} {strict : Bool} {src : String} {helper : Bool}

theorem single : Implements (step strict helper) (Acts strict helper) :=
  step_iff

theorem sequence_iff : Sequence strict helper h xs z ↔ Trace (step strict helper) h xs z := by
  apply from_steps single
  · intro a b
    constructor
    · intro ok; cases ok; rfl
    · rintro rfl; exact .done
  · intro a l rest b
    constructor
    · intro ok
      cases ok with
      | next hit tail => exact ⟨_,hit,tail⟩
    · rintro ⟨_,hit,tail⟩; exact .next hit tail

theorem clean (trace : Trace (step strict helper) h xs z)
    (start : h.extra.invalid = false) : z.extra.invalid = false :=
  (sequence_iff.mpr trace).valid start

theorem caught {xs ys} {a}
    (trace : Trace (step strict helper) h (xs ++ .caught true a :: ys) z) :
    ∃ s t, Trace (step strict helper) h xs s ∧
      perform strict s a = some (.typeError,t) ∧ t.extra.invalid = false ∧
      Trace (step strict helper) t ys z := by
  obtain ⟨s,t,before,hit,after⟩ := at_call.mp trace
  obtain ⟨rule,ok⟩ := step_iff.mp hit
  change Protected strict true s a t at rule
  rcases rule with thrown | ⟨bad,_⟩
  · exact ⟨s,t,before,thrown,ok,after⟩
  · cases bad

def View (helper strict : Bool) := File SearchScripts.lexAll DescriptorView.parse
  (fun p => some (DescriptorView.initial p)) id (step strict helper)
  (fun p => DescriptorView.safe p = true ∧ DescriptorView.obligation p = true) strict

theorem file : DescriptorView.Pass helper strict src ↔ View helper strict src := by
  rw [View,file_iff]
  constructor
  · rintro ⟨ts,p,read,parsed,safe,observed,t,ran⟩
    exact ⟨ts,p,read,parsed,⟨safe,observed⟩,_,t,rfl,sequence_iff.mp ran⟩
  · rintro ⟨ts,p,read,parsed,⟨safe,observed⟩,w,t,seed,trace⟩
    cases seed
    exact ⟨ts,p,read,parsed,safe,observed,t,sequence_iff.mpr trace⟩

end JsProof.JSCert.Registered.DescriptorScript
