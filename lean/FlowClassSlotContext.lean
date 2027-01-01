import FlowClassSlotShadow

/-! Keep syntax rejection and successful function execution distinct.
    Both paths use the original source and the same mode guards. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ArgumentContexts.ContextFlow
open Objects DescriptorScripts
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open ArgumentScripts.MapFlow (Code)

def compile (strict helper : Bool) : Program → Code Unit
  | .eval p => reject strict p
  | .shadow p => insist helper (shadow strict p)

def Traced (strict helper : Bool) (p : Program) (t : Store) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (compile strict helper p) fresh)
    (Flow.VM.start (.done ()) t)

theorem completes_iff {strict helper p} :
    (∃ t, Traced strict helper p t) ↔ Completes strict helper p := by
  cases p with
  | eval p =>
    constructor
    · rintro ⟨_,trace⟩
      exact (rejected.mp (Flow.VM.execution_iff.mp trace)).1
    · intro failed
      exact ⟨fresh,Flow.VM.execution_iff.mpr (rejected.mpr ⟨failed,rfl⟩)⟩
  | shadow p =>
    constructor
    · rintro ⟨t,trace⟩
      obtain ⟨used,run⟩ := Flow.Linear.insisting.mp (Flow.VM.execution_iff.mp trace)
      exact ⟨used,t,shadow_iff.mp run⟩
    · rintro ⟨used,t,run⟩
      exact ⟨t,Flow.VM.execution_iff.mpr (Flow.Linear.insisting.mpr ⟨used,shadow_iff.mpr run⟩)⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ ∃ t, Traced strict helper p t

theorem pass_iff {helper strict effective} :
    Pass helper strict effective ↔ ArgumentContexts.Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,l,r,trace⟩
    exact ⟨ts,p,l,r,completes_iff.mp trace⟩
  · rintro ⟨ts,p,l,r,proof⟩
    exact ⟨ts,p,l,r,completes_iff.mpr proof⟩

end JsProof.Test262.ArgumentContexts.ContextFlow
