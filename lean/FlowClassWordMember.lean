import FlowClassWordCall

/-! Bind each assignment to its helper call. Locals can be discarded only after inspecting the final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWordFallback.BindingFlow
open Objects
open Flow.Linear (machine isolate)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpWord (Argument Binding Builtin Reloaded Compared Projects)
open RegExpWord.BindingFlow (Routine active reload reload_iff replace replace_iff
  project project_iff subject_valid)
open RegExpWord.WordFlow (walk history_iff)
open RegExpSteps.StepFlow (Schedule)
open StringScripts (World)
variable {p : Body} {b d : Binding} {a : Argument} {h : World} {xs ys : List Argument}

def helper (p : Body) (pads : Schedule) (a : Argument) : Routine Unit :=
  (replace a).bind fun _ => .read fun d =>
    (isolate d.realm (call p pads d)).bind fun _ => .done ()

theorem helper_iff :
    (∃ pads, Flow.Runs machine (helper p pads a) b () d) ↔ Used p b a d := by
  constructor
  · rintro ⟨pads,run⟩
    obtain ⟨_,_,first,rest⟩ := Flow.Runs.bind_iff.mp run
    have eq := replace_iff.mp first
    cases rest with
    | read inner =>
      obtain ⟨⟨_,endRealm⟩,_,seen,last⟩ := Flow.Runs.bind_iff.mp inner
      obtain ⟨result,rfl⟩ := Flow.Linear.isolate_iff.mp seen
      cases last
      obtain ⟨ready,compared,kept⟩ := (return_iff eq.fallback).mp
        ⟨pads,endRealm,result,rfl⟩
      exact ⟨RegExpWord.reentry _,eq,ready,_,compared,kept⟩
  rintro ⟨_,eq,ready,h,compared,kept⟩
  obtain ⟨pads,_,ran,_⟩ := (return_iff eq.fallback).mpr ⟨ready,compared,kept⟩
  exact ⟨pads,.bind (replace_iff.mpr eq)
    (.read (.bind (Flow.Linear.isolate_iff.mpr ⟨ran,rfl⟩) .done))⟩

theorem agreement {pads} (ok : Flow.Runs machine (helper p pads a) b () d) :
    d = b.argument a :=
  RegExpWord.BindingFlow.exact_binding (helper_iff.mp ⟨pads,ok⟩).2.1

end JsProof.Test262.RegExpWordFallback.BindingFlow
