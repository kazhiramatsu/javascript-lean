import Test262ModuleScheduleRun

/-!
Source-to-observation evidence for top-level await graphs with either
a string or a dense array as their shared trace. The traversal proves
a unique order independently of the log's expected contents.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleSchedule
open Modules (File)
open ModuleTraversal (Runs run)

def check (array : Bool) (files : List File) : Bool := Id.run do
  let some p := Read.decode array files | return false
  let some r := run p.code p.name | return false
  return ModuleSourceBinding.unique files &&
    decide (Modules.link (db p.code) p.name = some .ready) &&
    checkLog p {} r.last.trace

structure Verified (array : Bool) (files : List File) (p : Program) (r : ModuleTraversal.Result) : Prop where
  reads : Read.Reads array files p
  names : ModuleSourceBinding.unique files = true
  linked : Modules.Links (db p.code) p.name .ready
  order : Runs p.code p.name r
  log : Observes p {} r.last.trace

def Pass (array : Bool) (files : List File) := ∃ p r, Verified array files p r

theorem sound {array files} (ok : check array files = true) : Pass array files := by
  unfold check at ok
  cases read : Read.decode array files with
  | none => rw [read] at ok; contradiction
  | some p =>
    simp only [read] at ok
    cases step : run p.code p.name with
    | none => simp only [step] at ok; contradiction
    | some r =>
      rw [step] at ok
      change (_ && _ && checkLog p {} r.last.trace) = true at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨p,r,Read.decoded read,ok.1.1,Modules.link_sound ok.1.2,
        ModuleTraversal.ran step,observed ok.2⟩

theorem Verified.all_runs {a files p r} (v : Verified a files p r) {u}
    (other : Runs p.code p.name u) : Observes p {} u.last.trace := by
  cases v.order.unique other
  exact v.log

end JsProof.Test262.ModuleSchedule
