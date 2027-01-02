import JModelModuleFailureRead
import JModelModuleFailureNotice

/-!
Exact Script plus the throwing dependency, with every assertion
schedule. Each successful run determines the full prefix history
and the report for every reached assertion including its own queue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ErroredFile
open Test262 Test262.DynamicErrored
open FailureCache (Fault)
open FailureNotice (Client)
open Flow (Runs System)
open Flow.Linear (machine)
open ModuleDynamic (returned)
open Modules (File)
open Values (Text)
variable {W Q R : Type} {sys : System W Q R} {s : W} {strict : Bool}
  {root dep : File} {p : DynamicErrored.Program} {msg : Text} {f : Fault}

def Evidence (sys : System W Q R) (s : W) (strict : Bool)
    (root dep : File) (p : DynamicErrored.Program) (msg : Text) (f : Fault) :=
  FailureRead.Site sys s strict root dep p msg f ∧
    ∀ timing, ∃ u t, Client p f timing u t

theorem evidence_iff : Evidence sys s strict root dep p msg f ↔
    Completed strict root dep p msg f := by
  rw [Evidence,FailureRead.site_iff]
  constructor
  · rintro ⟨⟨a,b,c,d,e,rfl,fresh⟩,clients⟩
    refine ⟨a,b,c,d,e,rfl,fresh,?_⟩
    intro timing
    obtain ⟨u,t,run⟩ := clients timing
    exact ⟨u,t,FailureNotice.client_iff.mp run,FailureNotice.clean run,
      (FailureNotice.notified run.2).2⟩
  · intro h
    refine ⟨⟨h.caller,h.resolution,h.valid,h.throwing,h.linked,h.reason,h.fresh⟩,?_⟩
    intro timing
    obtain ⟨u,t,run,_⟩ := h.run timing
    exact ⟨u,t,FailureNotice.client_iff.mpr run⟩

def Observation (sys : System W Q R) (s : W) (strict : Bool) (files : List File) : Prop :=
  ∃ root dep p msg f, files = [root,dep] ∧ Evidence sys s strict root dep p msg f

theorem file (sys : System W Q R) (s : W) (strict : Bool) (files : List File) :
    DynamicErrored.Pass strict files ↔
    Observation sys s strict files := by
  unfold Observation
  constructor
  · rintro ⟨root,dep,p,msg,f,eq,h⟩; exact ⟨_,_,_,_,_,eq,evidence_iff.mpr h⟩
  · rintro ⟨root,dep,p,msg,f,eq,h⟩; exact ⟨_,_,_,_,_,eq,evidence_iff.mp h⟩

theorem reason (h : Evidence sys s strict root dep p msg f) (timing : Nat → Bool) :
    ∃ u t, Client p f timing u t ∧ u.cache.evaluations = 1 ∧
      u.calls.tasks.fresh = p.more+2 ∧ u.calls.requests = requests p.path (p.more+2) ∧
      u.calls.tasks.unhandled = [] ∧ t.queue = [] ∧
      ∀ i, i < p.more+2 → u.calls.tasks.lookup i = some (.settled f.outcome) ∧
        ∃ report, Runs machine (FailureChecks.test f.heap (timing i) f.outcome) () report () ∧
          Observed f.outcome returned report := by
  have same := (evidence_iff.mp h).reason
  subst f
  obtain ⟨u,t,run⟩ := h.2 timing
  have clean := FailureNotice.clean run
  have registry := clean.after.registry
  refine ⟨u,t,run,clean.once,registry.count,registry.requestsSent,registry.handled,
    (FailureNotice.notified run.2).2.2.2,?_⟩
  intro i lt
  obtain ⟨report,ran,seen⟩ := clean.after.checks i lt
  exact ⟨registry.identity i lt,report,FailureChecks.test_iff.mpr ⟨ran,rfl⟩,seen⟩

end JsProof.JSCert.Registered.ErroredFile
