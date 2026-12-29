import Test262ModuleDfsRun

/-!
The dynamic request belongs to the same synchronous cycle. Static
evaluation visits all siblings without waiting for a host promise.
Every child is finished before its namespace can reach the checker,
irrespective of the resolution order of the import promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleDfs
open Values
open Modules (File)
open ModuleTraversal (Runs run)
open ModuleImportReaction (Waits space)

def check (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  let some r := run p.code p.name | return false
  let some s := effects p {} r.last.trace | return false
  let some target := s.request | return false
  return ModuleSourceBinding.unique files &&
    decide (Modules.link p.db p.name = some .ready) &&
    decide (r.plan.roots.lookup target = some p.name) &&
    ModuleAncestors.member target r.last.finished &&
    decide (ModuleLive.resolve p.db target "then" = some .absent) &&
    decide (p.root.length = 2) &&
    decide (s.log.entries = some [.text p.root.first,.text p.root.second])

structure Verified (files : List File) (p : Program) (r : ModuleTraversal.Result)
    (s : Frame) (target : String) : Prop where
  sources : Read.Reads files p
  names : ModuleSourceBinding.unique files = true
  linked : Modules.Links p.db p.name .ready
  staticRun : Runs p.code p.name r
  issued : Calls p {} r.last.trace s
  request : s.request = some target
  owner : r.plan.roots.lookup target = some p.name
  completed : target ∈ r.last.finished
  ordinary : Modules.Resolves p.db (.query [] ⟨target,"then"⟩) .absent
  delivery : ∀ late, Waits space late true
  length : p.root.length = 2
  order : s.log.entries = some [.text p.root.first,.text p.root.second]

def Pass (files : List File) := ∃ p r s t, Verified files p r s t

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases parse : Read.decode files with
  | none => rw [parse] at ok; contradiction
  | some p =>
    simp only [parse] at ok
    cases walk : run p.code p.name with
    | none => rw [walk] at ok; contradiction
    | some r =>
      simp only [walk] at ok
      cases calls : effects p {} r.last.trace with
      | none => rw [calls] at ok; contradiction
      | some s =>
        simp only [calls] at ok
        cases request : s.request with
        | none => rw [request] at ok; contradiction
        | some t =>
          rw [request] at ok
          change (_ && _ && _ && _ && _ && _ &&
            decide (s.log.entries = some [.text p.root.first,.text p.root.second])) = true at ok
          simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
          obtain ⟨⟨⟨⟨⟨⟨names,link⟩,owner⟩,finished⟩,absent⟩,len⟩,order⟩ := ok
          exact ⟨p,r,s,t,Read.decoded parse,names,Modules.link_sound link,ModuleTraversal.ran walk,
            called calls,request,owner,ModuleAncestors.member_iff.mp finished,
            Modules.resolve_sound absent,fun late => ModuleImportReaction.waits rfl late true,len,order⟩

theorem Verified.no_reentry {files p r s target} (v : Verified files p r s target)
    {u} (again : ModuleCache.Extends p.code r target u) :
    u.last.trace = r.last.trace ∧ u.last.promises = r.last.promises ∧
    u.last.started = r.last.started ∧ u.last.finished = r.last.finished :=
  again.unchanged v.staticRun v.owner

theorem Verified.all_runs {files p r s target} (v : Verified files p r s target)
    {t log} (h : Runs p.code p.name t) (events : Calls p {} t.last.trace log) :
    log.log.entries = some [.text p.root.first,.text p.root.second] := by
  cases v.staticRun.unique h
  cases v.issued.unique events
  exact v.order

end JsProof.Test262.ModuleDfs
