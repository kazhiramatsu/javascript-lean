import FlowModuleJobsDriver
import FlowModuleAsyncDelivery

/-! Race and replacement clients share the final FIFO drain. Keep the
helper selection, body boundary and observed comparison as independent
requirements of both whole-source judgments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleJobsComposition
open ModuleAsync (World V Outcome normal)
open ModuleAsyncComposition (Task Command started attach suspend)
open Flow.Linear (effect store expansion machine)
open Flow (Runs)

def Trace (helper : Bool) (p : ModuleJobs.Program) (s t : World) :=
  p.helper = helper ∧ Driver p s ∧ ModuleAsyncComposition.Delivery s t ∧
    ModuleJobs.Witness p t

theorem trace_iff {helper : Bool} {p : ModuleJobs.Program} {s t : World} :
    Trace helper p s t ↔ ModuleJobs.Success helper p s t := by
  rw [Trace,driver_iff,ModuleAsyncComposition.delivery_iff]
  constructor
  · rintro ⟨mode,run,⟨delivery,host⟩,seen⟩; exact ⟨mode,run,delivery,host,seen⟩
  · rintro ⟨mode,run,delivery,host,seen⟩; exact ⟨mode,run,⟨delivery,host⟩,seen⟩

theorem Trace.comparison {p : ModuleJobs.Race} {s t : World}
    (h : Trace true (.race p) s t) :
    t.compared = [p.expected.map Values.Datum.text] ∧ t.failures = 0 ∧ t.reports = [false] :=
  (trace_iff.mp h).comparison

theorem Trace.exit {p : ModuleJobs.Replacement} {s t : World}
    (h : Trace false (.loop p) s t) :
    ∃ (xs : List Nat) (last : Nat),
      Replaced p (xs.map (fun id => (id,true)) ++ [(last,false)]) s ∧
      p.comparisons.all (ModuleJobs.matchesLog s.log) = true := by
  obtain ⟨seen,run⟩ := h.2.1
  obtain ⟨xs,last,rfl,tests⟩ := run.exit
  exact ⟨xs,last,run,tests⟩

def Pass (helper : Bool) (source : String) : Prop :=
  ∃ header body ts p s t, source = header ++ body ∧ headerOK header = true ∧
    ModuleJobs.lexAll body = .ok ts ∧ ModuleAsync.Read.Scanned false (bytes body) ts ∧
    ModuleJobs.parse ts = some p ∧ Trace helper p s t

theorem pass_iff {helper : Bool} {source : String} : Pass helper source ↔ ModuleJobs.Pass helper source := by
  constructor
  · rintro ⟨head,body,ts,p,s,t,bind,comment,lex,scan,read,run⟩
    exact ⟨head,body,ts,p,s,t,bind,comment,lex,scan,read,trace_iff.mp run⟩
  · rintro ⟨head,body,ts,p,s,t,bind,comment,lex,scan,read,run⟩
    exact ⟨head,body,ts,p,s,t,bind,comment,lex,scan,read,trace_iff.mpr run⟩

theorem pass {helper : Bool} {source header body : String} {ts : ModuleJobs.Tokens}
    {p : ModuleJobs.Program} (bind : source = header ++ body)
    (comment : headerOK header = true) (lex : ModuleJobs.lexAll body = .ok ts)
    (parsed : ModuleJobs.parse ts = some p) (evaluation : ModuleJobs.check helper p = true) :
    Pass helper source :=
  pass_iff.mpr (ModuleJobs.pass bind comment lex parsed evaluation)

end JsProof.Test262.ModuleJobsComposition
