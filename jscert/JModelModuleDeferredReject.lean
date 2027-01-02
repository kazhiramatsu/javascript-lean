import FlowDynamicSourceTrace
import Test262DynamicDeferredAbrupt

/-!
The retained syntax is import.defer. Only its abrupt-conversion arm
can share the source-expression VM, because in this arm neither phase
is submitted to the loader. Record the single conversion call before
the caller handles the result, for both registration timings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.DeferredReject
open Test262 Test262.DynamicDeferredAbrupt
open DynamicSourceComposition (Trace issued_iff trace_iff expected)
open ModuleDynamic (Cause)
open Flow (System Runs)

variable {Q R : Type} {sys : System Test262.Runtime.Tokens Q R}
  {strict : Bool} {root : Modules.File} {files : List Modules.File}
  {s : DynamicSource.Script} {v : Values.Text}

def Source (sys : System Test262.Runtime.Tokens Q R) (strict : Bool)
    (source : String) (s : DynamicSource.Script) :=
  Negative.Imports.Permitted strict (DynamicDormant.phaseSite "defer") ∧
    ∃ ts, Runtime.Lex.Scanned true true (bytes source) ts ∧
      Runs sys (.action (fun t => (DynamicSource.parseWith "defer" t).map fun p => (p,[]))
        "expected a complete import.defer Script") ts s []

theorem source_iff : Source sys strict root.source s ↔ Reads strict root.source s := by
  constructor
  · rintro ⟨grammar,ts,scanned,ran⟩
    refine ⟨grammar,ts,scanned,?_⟩
    rw [Runs.action_iff] at ran
    cases eq : DynamicSource.parseWith "defer" ts <;> rw [eq] at ran
    · contradiction
    · cases ran; rfl
  · rintro ⟨grammar,ts,scanned,read⟩
    exact ⟨grammar,ts,scanned,Runs.action_iff.mpr (by rw [read]; rfl)⟩

def Failed (sys : System Test262.Runtime.Tokens Q R) (strict : Bool)
    (root : Modules.File) (s : DynamicSource.Script) (v : Values.Text) :=
  Source sys strict root.source s ∧
    s.program.argument = .object v ∧ s.program.frame.entersOnce = true ∧
    s.program.test.observes (.conversion v) = true ∧
    ∀ early, ∃ first jobs t, Trace s (.conversion v) early first jobs t

theorem failed_iff : Failed sys strict root s v ↔ Rejected strict root s v := by
  constructor
  · rintro ⟨read,arg,entered,expectedCall,both⟩
    obtain ⟨_,_,_,later⟩ := both false
    have converted := (issued_iff.mp (trace_iff.mp later).1).1
    refine ⟨source_iff.mp read,entered,arg,converted,?_,expectedCall,fun early => ?_⟩
    · rw [arg]; exact .abrupt
    · obtain ⟨first,jobs,t,ran⟩ := both early
      exact ⟨t,ModuleDynamicComposition.success_iff.mp ⟨first,jobs,(trace_iff.mp ran).2⟩⟩
  · intro h
    refine ⟨source_iff.mpr h.read,h.specifier,h.entered,h.assertion,fun early => ?_⟩
    obtain ⟨t,done⟩ := h.delivered early
    obtain ⟨first,jobs,ran⟩ := ModuleDynamicComposition.success_iff.mpr done
    exact ⟨first,jobs,t,trace_iff.mpr
      ⟨issued_iff.mpr ⟨h.conversion,by rw [h.specifier]; rfl⟩,ran⟩⟩

def GraphObservation (sys : System Test262.Runtime.Tokens Q R) (strict : Bool) (files : List Modules.File) : Prop :=
  ∃ root s v, files = [root] ∧ Failed sys strict root s v

theorem file (sys : System Test262.Runtime.Tokens Q R) :
    DynamicDeferredAbrupt.Pass strict files ↔ GraphObservation sys strict files := by
  unfold GraphObservation
  constructor
  · rintro ⟨root,s,v,rfl,h⟩; exact ⟨root,s,v,rfl,failed_iff.mpr h⟩
  · rintro ⟨root,s,v,rfl,h⟩; exact ⟨root,s,v,rfl,failed_iff.mp h⟩

theorem settled (h : Failed sys strict root s v) (early : Bool) :
    ∃ key first jobs t, expected s.operand s.program.argument = ⟨true,[key],[]⟩ ∧
      Trace s (.conversion v) early first jobs t ∧ t.engine.queue = [] ∧
      t.assertions = [((Cause.conversion v).reason,true)] ∧
      t.reports = [ModuleDynamic.returned] ∧ t.engine.unhandled = [] := by
  obtain ⟨first,jobs,t,run⟩ := h.2.2.2.2 early
  have issued := (trace_iff.mp run).1
  rw [h.2.1] at issued
  obtain ⟨k,_,log,_⟩ := DynamicSourceComposition.abrupt issued
  exact ⟨k,first,jobs,t,by rw [h.2.1,log],run,run.effects⟩

end JsProof.JSCert.Registered.DeferredReject
