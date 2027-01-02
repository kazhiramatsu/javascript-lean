import FlowClassCaptureRun

/-! The setup, call and readback witnesses refer to exactly the same two
    intermediate heaps as the complete VM run. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCaptureReset.ResetFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch machine Confirms expectTrue)
open Flow.Linear.Commands (receipt)
open StringScripts (World)
open StringScripts.StringFlow (Code V fire fires allocate)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpMatch.AccessFlow (path path_effect check_effect)
open RegExpUnit (indexKey inputKey)
open RegExpArray.ArrayFlow (sample sample_effect compareAt compare_effect loopAt loop_effect)

theorem phases {p u} (done : Trace p u) :
    ∃ rx i h j t, RegExpContext.literal p.source = some rx ∧
      Runs machine (prepare p) RegExpContext.initial i h ∧
      Runs machine (invoke p rx i) h (.normal (some j)) t ∧
      Runs machine (verify p j) t () u ∧
      Prepared p rx i h ∧ RegExpContext.Invoked rx.rule i .exec (.text p.subject) h
        (.normal (some j),t) ∧ Inspected p j t u := by
  have complete := trace_iff.mp done
  rw [run] at complete
  obtain ⟨rx,form,next⟩ := Assign.bind_some_iff.mp complete
  obtain ⟨⟨i,h⟩,init,next⟩ := Assign.bind_some_iff.mp next
  obtain ⟨⟨out,t⟩,called,next⟩ := Assign.bind_some_iff.mp next
  cases out with
  | typeError | throwValue => cases next
  | normal answer =>
    cases answer with
    | none => cases next
    | some j =>
      have call := RegExpContext.invoked called
      exact ⟨rx,i,h,j,t,form,Flow.Linear.runs_iff.mpr ((prepare_effect p rx).trans init),
        RegExpContext.ContextFlow.run_iff.mpr call,
        (Flow.Linear.Commands.exact_run (verify_effect ..)).mpr next,
        prepared init,call,inspected next⟩

def Complete (p : Program) := ∃ u, Trace p u

theorem complete_iff {p} : Complete p ↔ Verified p := by
  constructor
  · rintro ⟨u,ran⟩
    obtain ⟨rx,i,h,j,t,form,_,_,_,ready,call,seen⟩ := phases ran
    obtain ⟨bound,slots⟩ := RegExpContext.bounded form
    exact ⟨rx,i,h,j,t,u,form,bound,slots,ready,call,seen,trace_iff.mp ran⟩
  rintro ⟨_,_,_,_,_,u,_,_,_,_,_,_,all⟩
  exact ⟨u,trace_iff.mpr all⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (RegExpUnicodeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ RegExpCaptureReset.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.RegExpCaptureReset.ResetFlow
