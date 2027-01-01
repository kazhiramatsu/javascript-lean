import FlowModuleDynamicLoad
import FlowModuleDynamicTrace

/-!
Use the same caller, goal, absence witness and fixture list. For each
allowed timing, run the exact registration plan and job queue. The file
comparison uses the relational grammar and host premises. The executable
checker separately requires its more restrictive decoder and fuel bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.ModuleDynamicComposition
open ModuleDynamic (State Scheduler Frame Reaction Cause layout returned assertionFailed)
open Flow.Linear (effect fetch insist machine)
open Flow (Runs)

open ModuleDynamic (Reads Goal)

def Pass (goal : Goal) (absent : Option String) (files : List Modules.File) : Prop :=
  ∃ root deps p c, files = root :: deps ∧ Reads goal root.source p ∧
    p.frame.entersOnce = true ∧ Failure ⟨root.name,absent,deps⟩ p.argument c ∧
    p.test.observes c = true ∧ ∀ early, ∃ last, Success p c early last

variable {files : List Modules.File} {absent : Option String} {goal : Goal}

theorem pass_iff : Pass goal absent files ↔ ModuleDynamic.Pass goal absent files := by
  constructor
  · rintro ⟨root,deps,p,c,eq,read,enters,fail,expect,all⟩
    refine ⟨root,deps,p,c,eq,read,enters,failure_iff.mp fail,expect,fun early => ?_⟩
    obtain ⟨last,ok⟩ := all early
    exact ⟨last,success_iff.mp ok⟩
  · rintro ⟨root,deps,p,c,eq,read,enters,fail,expect,all⟩
    refine ⟨root,deps,p,c,eq,read,enters,failure_iff.mpr fail,expect,fun early => ?_⟩
    obtain ⟨last,ok⟩ := all early
    exact ⟨last,success_iff.mpr ok⟩

theorem sound (h : ModuleDynamic.check goal absent files = true) : Pass goal absent files :=
  pass_iff.mpr (ModuleDynamic.sound h)

theorem both (h : ModuleDynamic.check (.script false) absent files = true) :
    ∀ strict, Pass (.script strict) absent files :=
  fun strict => pass_iff.mpr (ModuleDynamic.both h strict)

theorem Pass.effects (h : Pass goal absent files) :
    ∃ root deps p c a jobs t d more u, files = root :: deps ∧ Reads goal root.source p ∧
      Failure ⟨root.name,absent,deps⟩ p.argument c ∧ Trace p c false true a jobs t ∧
      Trace p c true true d more u ∧ t.engine.queue = [] ∧ u.engine.queue = [] ∧
      t.assertions = u.assertions ∧ t.reports = u.reports ∧
      t.resumed = u.resumed ∧ t.engine.unhandled = u.engine.unhandled := by
  obtain ⟨root,deps,p,c,eq,read,_,failure,_,all⟩ := h
  obtain ⟨t,a,jobs,x⟩ := all false
  obtain ⟨u,d,more,y⟩ := all true
  have late := success_iff.mp ⟨a,jobs,x⟩
  have early := success_iff.mp ⟨d,more,y⟩
  exact ⟨root,deps,p,c,a,jobs,t,d,more,u,eq,read,failure,x,y,
    late.no_more_jobs,early.no_more_jobs,late.same_observations early⟩

theorem checked {b : Bool} {root : Modules.File} {deps : List Modules.File} :
    ModuleDynamic.checkResult goal absent b (root :: deps) = true ↔
      ∃ p c, ModuleDynamic.decode goal root.source = some p ∧
        ModuleDynamic.rejection ⟨root.name,absent,deps⟩ p.argument = some c ∧
        p.frame.entersOnce = true ∧ p.test.observes c = b ∧
        ∀ early, ∃ first jobs last, Trace p c early b first jobs last ∧ jobs.length < 5 := by
  rw [ModuleDynamic.checkResult]
  constructor
  · intro ok
    split at ok
    · contradiction
    · rename_i p decoded
      split at ok
      · contradiction
      · rename_i c rejected
        simp only [Bool.and_eq_true_iff] at ok
        obtain ⟨⟨⟨entered,expected⟩,late⟩,early⟩ := ok
        refine ⟨p,c,decoded,rejected,entered,of_decide_eq_true expected,fun t => ?_⟩
        cases t
        · exact bounded.mp late
        · exact bounded.mp early
  · rintro ⟨p,c,decoded,rejected,entered,expected,all⟩
    rw [decoded]
    dsimp only
    rw [rejected]
    simp only [Bool.and_eq_true_iff]
    exact ⟨⟨⟨entered,decide_eq_true expected⟩,bounded.mpr (all false)⟩,bounded.mpr (all true)⟩

end JsProof.Test262.ModuleDynamicComposition
