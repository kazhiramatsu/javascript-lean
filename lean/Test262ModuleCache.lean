import Test262ModuleCacheRun

/-!
Two successful evaluation requests, one shared module map. A dynamic
namespace is delivered only when the target has finished and its "then"
export is absent. The reaction then reads the live binding, if requested.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleCache
open Modules (File)
open ModuleTraversal (Runs run)
open ModuleLive (Env)

def check (files : List File) : Bool := Id.run do
  let some p := Read.decode files | return false
  let some r := run p.before p.client.first | return false
  let some t := extend p.code r p.client.target | return false
  let some s := ModuleLive.instantiate p.db p.graph | return false
  let some u := effects p s t.last.trace | return false
  return ModuleSourceBinding.unique files &&
    decide (Modules.link p.db p.name = some .ready) &&
    decide (Modules.link p.db p.client.target = some .ready) &&
    ModuleAncestors.member p.client.first r.last.finished &&
    ModuleAncestors.member p.client.target t.last.finished &&
    decide (ModuleLive.lookup p.db p.client.target "then" = some .absent) &&
    finish p u

structure Ready (p : Program) (r t : ModuleTraversal.Result) : Prop where
  entry : Modules.Links p.db p.name .ready
  dynamic : Modules.Links p.db p.client.target .ready
  dependencies : Runs p.before p.client.first r
  requested : Extends p.code r p.client.target t
  first : p.client.first ∈ r.last.finished
  target : p.client.target ∈ t.last.finished
  ordinary : ModuleLive.lookup p.db p.client.target "then" = some .absent

structure Verified (files : List File) (p : Program) (r t : ModuleTraversal.Result) (s u : Env) : Prop where
  reads : Read.Reads files p
  names : ModuleSourceBinding.unique files = true
  graph : Ready p r t
  created : ModuleLive.instantiate p.db p.graph = some s
  effects : Executes p s t.last.trace u
  reaction : ∃ q, deliver {} p.client.target = some q ∧
    q.queue = [(p.client.target,space)] ∧ q.lookup 0 = some (.settled space) ∧ q.unhandled = []
  done : Observes p u

def Pass (files : List File) := ∃ p r t s u, Verified files p r t s u

theorem sound {files} (ok : check files = true) : Pass files := by
  unfold check at ok
  cases read : Read.decode files with
  | none => rw [read] at ok; contradiction
  | some p =>
    simp only [read] at ok
    cases step : run p.before p.client.first with
    | none => rw [step] at ok; contradiction
    | some r =>
      simp only [step] at ok
      cases next : extend p.code r p.client.target with
      | none => rw [next] at ok; contradiction
      | some t =>
        simp only [next] at ok
        cases init : ModuleLive.instantiate p.db p.graph with
        | none => rw [init] at ok; contradiction
        | some s =>
          simp only [init] at ok
          cases act : effects p s t.last.trace with
          | none => rw [act] at ok; contradiction
          | some u =>
            rw [act] at ok
            change (_ && _ && _ && _ && _ && _ && finish p u) = true at ok
            simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
            obtain ⟨⟨⟨⟨⟨⟨names,entry⟩,child⟩,first⟩,target⟩,plain⟩,goal⟩ := ok
            exact ⟨p,r,t,s,u,Read.decoded read,names,
              ⟨Modules.link_sound entry,Modules.link_sound child,ModuleTraversal.ran step,
                extended next,ModuleAncestors.member_iff.mp first,
                ModuleAncestors.member_iff.mp target,plain⟩,
              init,executed act,delivered {} p.client.target,observed goal⟩

theorem Verified.all_runs {files p r t s u} (h : Verified files p r t s u) {r' t' u'}
    (staticRun : Runs p.before p.client.first r')
    (dynamicRun : Extends p.code r' p.client.target t') (body : Executes p s t'.last.trace u') :
    u = u' ∧ Observes p u' := by
  cases h.graph.dependencies.unique staticRun
  cases h.graph.requested.unique dynamicRun
  cases h.effects.unique body
  exact ⟨rfl,h.done⟩

theorem Verified.exactly_once {files p r t s u} (h : Verified files p r t s u) :
    t.last.started.Nodup ∧ t.last.finished.Nodup ∧ p.client.target ∈ t.last.started := by
  have c := h.graph.requested.terminal
  exact ⟨c.starts.once,c.ends.once,
    (c.starts.iff _).mp ((c.ends.iff _).mpr h.graph.target)⟩

end JsProof.Test262.ModuleCache
