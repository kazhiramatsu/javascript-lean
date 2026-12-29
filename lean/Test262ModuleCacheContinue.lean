import Test262ModuleTraversalRun

/-!
ECMA-262 §16.2.1.6. A new dynamic root after a successful static
dependency finishes. No outstanding jobs or failed modules at the
boundary. Carry over the visited components, effects, and capabilities.
The previous evaluation order is historical. It must not reintroduce
waits on modules that have already reached evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.ModuleCache
open ModuleTraversal

def saved (p : Plan) : Plan where
  fresh := p.fresh
  roots := p.roots

def beginNext (r : ModuleTraversal.Result) (p : Plan) : World :=
  {r.last with active := p.waiting}

def extend (db : Code) (r : ModuleTraversal.Result) (target : String) : Option ModuleTraversal.Result := do
  let p ← visit db (visitBudget db) (saved r.plan) [.visit target]
  let s ← launch db (beginNext r p) p.initial
  let t ← drain db (p.graph db) (jobBudget db) s
  if p.closed db && t.closed db then return ⟨p,t⟩ else none

structure Extends (db : Code) (r : ModuleTraversal.Result) (target : String) (t : ModuleTraversal.Result) : Prop where
  walk : Visits db (saved r.plan) [.visit target] t.plan
  turn : ∃ w, Launches db (beginNext r t.plan) t.plan.initial w ∧
    Drains db (t.plan.graph db) w t.last
  terminal : Closed db t.plan t.last

theorem extended {db r target t} (h : extend db r target = some t) : Extends db r target t := by
  obtain ⟨p,a,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨s,b,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨u,c,h⟩ := Objects.Assign.bind_some_iff.mp h
  by_cases good : (p.closed db && u.closed db) = true
  · simp only [ite_eq_left good] at h
    cases h
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp good
    exact ⟨visited a,⟨s,launched b,drained c⟩,complete d e⟩
  · simp only [ite_eq_right good] at h
    contradiction

theorem Extends.unique {db r target t u} (a : Extends db r target t)
    (b : Extends db r target u) : t = u := by
  cases t with
  | mk p s =>
    cases u with
    | mk q v =>
      have same : p = q := a.walk.unique b.walk
      subst q
      obtain ⟨w,la,da⟩ := a.turn
      obtain ⟨w',lb,db'⟩ := b.turn
      cases la.unique lb
      have state : s = v := da.unique db'
      cases state
      rfl

theorem cached {db target owner} {p : Plan} (seen : p.roots.lookup target = some owner) :
    Visits db (saved p) [.visit target] (saved p) := by
  have known : (saved p).known target = true := by
    unfold Plan.known saved
    rw [seen]
    rfl
  exact .next (revisit known) .nil

theorem no_new_wait {p : Plan} {parent child owner} (seen : p.roots.lookup child = some owner) :
    (saved p).connect parent child = some (saved p) := by
  rw [outside (p := saved p) (x := parent) (owner := owner) rfl seen]
  rfl

theorem Extends.reused {db r target t owner} (h : Extends db r target t)
    (quiet : r.last.promises.queue = []) (seen : r.plan.roots.lookup target = some owner) :
    t.plan = saved r.plan ∧ t.last = beginNext r (saved r.plan) := by
  have same := h.walk.unique (cached seen)
  obtain ⟨w,a,b⟩ := h.turn
  rw [same] at a b
  have eq : w = beginNext r (saved r.plan) := a.unique .done
  subst w
  exact ⟨same,b.unique (.done quiet)⟩

theorem Extends.unchanged {before db root r target t owner}
    (initial : Runs before root r) (h : Extends db r target t)
    (seen : r.plan.roots.lookup target = some owner) :
    t.last.trace = r.last.trace ∧ t.last.promises = r.last.promises ∧
    t.last.started = r.last.started ∧ t.last.finished = r.last.finished := by
  rw [(h.reused initial.terminal.queue seen).2]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ModuleCache
