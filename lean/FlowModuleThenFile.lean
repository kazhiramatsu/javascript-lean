import FlowModuleThenTrace

/-!
Both Script modes and the Module goal use the same VM comparison.
The executable check still validates the original graph and search
bounds. Its accepted job order supplies the exact required budget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleThenComposition
open ModuleThen (State World View Request Reaction Engine Action)
open ModuleDynamic (returned assertionFailed)
open Async (Outcome)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open Objects.Assign (bind_some_iff)

def Pass (ctx : ModuleThen.Context) (files : List Modules.File) : Prop :=
  ∃ r t, ModuleThen.Reads ctx files r ∧ Success r t

variable {ctx : ModuleThen.Context} {files : List Modules.File} {r : Request} {t : State}

theorem pass_iff : Pass ctx files ↔ ModuleThen.Pass ctx files := by
  constructor
  · rintro ⟨req,last,read,success⟩
    exact ⟨req,last,read,success_iff.mp success⟩
  · rintro ⟨req,last,read,success⟩
    exact ⟨req,last,read,success_iff.mpr success⟩

theorem sound (h : ModuleThen.check ctx files = true) : Pass ctx files :=
  pass_iff.mpr (ModuleThen.sound h)

theorem both {helper : Bool}
    (h : ModuleThen.check ⟨.script false,helper⟩ files = true) :
    ∀ strict, Pass ⟨.script strict,helper⟩ files :=
  fun mode => pass_iff.mpr (ModuleThen.both h mode)

theorem evaluated {ok : Bool} (h : ModuleThen.evaluate r = some t) (post : verdict r ok t = true) :
    ∃ w first jobs, r.execute = some w ∧ Trace r ok w first jobs t := by
  rw [ModuleThen.evaluate] at h
  obtain ⟨w,world,h⟩ := bind_some_iff.mp h
  obtain ⟨_,absent,h⟩ := bind_some_iff.mp h
  obtain ⟨first,init,done⟩ := bind_some_iff.mp h
  obtain ⟨jobs,ran⟩ := history (ModuleThen.driven done)
  exact ⟨w,first,jobs,world,trace_iff.mpr ⟨ModuleTree.allowed absent,init,ran,post⟩⟩

theorem checked : ModuleThen.check ctx files = true ↔
    ∃ r w first jobs last, ModuleThen.Read.graph ctx files = some r ∧ r.execute = some w ∧
      Trace r true w first jobs last := by
  rw [ModuleThen.check]
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i req read
      split at ok
      · contradiction
      · rename_i last done
        obtain ⟨w,first,jobs,linked,trace⟩ := evaluated (ok := true) done ok
        exact ⟨req,w,first,jobs,last,read,linked,trace⟩
  · rintro ⟨req,w,first,jobs,last,read,linked,trace⟩
    obtain ⟨absent,init,_,post⟩ := trace_iff.mp trace
    have done := (trace.replay _).mpr (Nat.lt_succ_self _)
    have h : ModuleThen.evaluate req = some last := by
      rw [ModuleThen.evaluate,linked]
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [absent]
      change (ModuleThen.initial req w >>= _) = _
      rw [init]
      exact done
    rw [read]
    dsimp only
    rw [h]
    exact post

theorem failed_probe (h : ModuleThen.probe ctx files = some false) :
    ∃ req w first jobs last, ModuleThen.Reads ctx files req ∧
      req.execute = some w ∧ Trace req false w first jobs last ∧
      last.reports = [assertionFailed] ∧ ¬ ModuleThen.Delivered req last := by
  rw [ModuleThen.probe] at h
  obtain ⟨req,read,h⟩ := bind_some_iff.mp h
  obtain ⟨last,done,h⟩ := bind_some_iff.mp h
  split at h
  · contradiction
  · obtain ⟨_,bad,_⟩ := bind_some_iff.mp h
    obtain ⟨w,first,jobs,linked,trace⟩ :=
      evaluated (ok := false) done (ModuleTree.allowed bad)
    exact ⟨req,w,first,jobs,last,ModuleThen.parsed read,linked,trace,trace.failed⟩

theorem Pass.effects (h : Pass ctx files) :
    ∃ req w first jobs last, ModuleThen.Reads ctx files req ∧
      ModuleEffectsComposition.Evaluated (ModuleGlobal.model ModuleGlobal.standard)
        [req.target] req.name w ∧ Trace req true w first jobs last ∧
      jobs.map operation = req.operations ∧ last.engine.queue = [] ∧
      last.reports = [returned] ∧ last.view.world.helpers = req.helperCalls ∧
      last.view.comparisons = req.expected := by
  obtain ⟨req,last,read,w,first,jobs,linked,trace⟩ := h
  obtain ⟨_,_,ran,post⟩ := trace_iff.mp trace
  have delivered := valid_iff.mp post
  exact ⟨req,w,first,jobs,last,read,linked,trace,trace.order,ran.empty,
    delivered.reports,delivered.helpers,delivered.comparisons⟩

end JsProof.Test262.ModuleThenComposition
