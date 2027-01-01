import JModelFiles
import FlowClassTagFile
import FlowPromiseLiftFile
import FlowPromiseSurfaceFile
import FlowTemporalSubclassFile

/-!
Retain the observed tags, the result and restored state of each
promise client, and the counted subclass experiments for every live
Temporal realm. Do not choose a privileged host heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem object_display_tag :
    ObjectTag.Pass mode src ↔
      Accepted sys s ObjectTag.lexAll ObjectTag.parse mode src
        (fun p => ∃ t, p.commands.any ObjectTag.Command.observes = true ∧ ObjectTag.TagFlow.Executed p t) := by
  rw [← ObjectTag.TagFlow.pass_iff]
  exact execution

theorem promise_lift {helper} :
    PromiseLift.Pass helper mode src ↔
      Accepted sys s PromiseLift.lexAll PromiseLift.parse mode src
        (fun p => ∃ t, PromiseLiftComposition.Trace helper p t) := by
  rw [← PromiseLiftComposition.pass_iff]
  exact execution

theorem promise_surface {helper} :
    PromiseSurface.Pass helper mode src ↔
      Accepted sys s PromiseSurface.lexAll PromiseSurface.parse mode src
        (fun p => ∃ t, PromiseSurfaceComposition.Trace helper p t) := by
  rw [← PromiseSurfaceComposition.pass_iff]
  exact execution

theorem temporal_subclass :
    TemporalSubclass.Pass mode src ↔
      Accepted sys s TemporalSubclass.lexAll TemporalSubclass.parse mode src
        (fun p => ∃ b y, TemporalSubclassComposition.File mode p b y) := by
  rw [accepted_iff, ← TemporalSubclassComposition.pass_iff]
  constructor
  · rintro ⟨ts,p,b,y,lex,parsed,ran⟩
    exact ⟨ts,p,lex,parsed,b,y,ran⟩
  · rintro ⟨ts,p,lex,parsed,b,y,ran⟩
    exact ⟨ts,p,b,y,lex,parsed,ran⟩

end JsProof.JSCert.Registered.Files
