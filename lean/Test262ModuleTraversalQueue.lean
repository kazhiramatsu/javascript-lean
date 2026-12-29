import Test262ModuleTraversal
import Test262ModuleSourceBinding

/-!
Execution segments for a graph with primitive top-level awaits and
ordinary success. Each body starts once. At a suspension the current
execution capability remains pending. Its fulfillment reaction, not the
await resumption itself, is what unblocks other modules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleTraversal
open Values
open ModuleAncestors (Names Graph Gathers sequence collect)

inductive Job where
  | resume (name : String) (cap index : Nat) (rest : List Datum)
  | complete (name : String)
  deriving Repr

abbrev Promises := Async.State Job
abbrev Trace := List (String × Nat)

structure World where
  active : ModuleAncestors.State
  started : Names := []
  finished : Names := []
  trace : Trace := []
  promises : Promises := {}

def success (v : Datum) := Async.Outcome.fulfilled (.scalar v)

def pause (s : Promises) (x : String) (id index : Nat) (v : Datum)
    (rest : List Datum) : Option Promises := do
  let q ← s.alloc.settle s.fresh (success v)
  q.subscribe s.fresh (.resume x id index rest)

theorem queued {s : Promises} {x id index v rest t}
    (ok : pause s x id index v rest = some t) :
    t.queue = s.queue ++ [(.resume x id index rest,success v)] := by
  unfold pause at ok
  obtain ⟨q,init,ok⟩ := Objects.Assign.bind_some_iff.mp ok
  rw [Async.State.settle_pending s.allocated (success v) rfl] at init
  have value : q.lookup s.fresh = some (.settled (success v)) := by
    cases init; exact s.alloc.put_here _ _
  rw [Async.State.subscribe_settled value] at ok
  cases ok
  cases init
  change (s.queue ++ []) ++ [_] = _
  rw [List.append_nil]

def World.note (w : World) (x : String) (n : Nat) :=
  {w with trace := w.trace ++ [(x,n)]}

def World.finish (w : World) (x : String) := {w with finished := x :: w.finished}

def start (db : Code) (w : World) (x : String) : Option World := do
  if w.started.contains x then none else
    let src ← db.lookup x
    let u := {w.note x 0 with started := x :: w.started}
    match src.pauses with
    | [] => return u.finish x
    | first::rest =>
      let cap := w.promises.fresh
      let q ← w.promises.alloc.subscribe cap (.complete x)
      return {u with promises := ← pause q x cap 1 first rest}

theorem no_restart (db : Code) {w : World} {x} (seen : w.started.contains x = true) :
    start db w x = none := by
  rw [start,ite_eq_left seen]

def launch (db : Code) : World → Names → Option World
  | w,[] => some w
  | w,x::xs => do launch db (← start db w x) xs

inductive Launches (db : Code) : World → Names → World → Prop where
  | done : Launches db w [] w
  | next : start db w x = some u → Launches db u xs t → Launches db w (x::xs) t

theorem launched {db w xs t} (h : launch db w xs = some t) : Launches db w xs t := by
  induction xs generalizing w with
  | nil => cases h; exact .done
  | cons x xs ih =>
    rw [launch] at h
    obtain ⟨u,beginning,h⟩ := Objects.Assign.bind_some_iff.mp h
    exact .next beginning (ih h)

def resume (w : World) (x : String) (cap index : Nat) (rest : List Datum) : Option World := do
  let .pending [.complete target] ← w.promises.lookup cap | none
  guard (target = x)
  let u := w.note x index
  match rest with
  | [] => return {u with promises := ← w.promises.settle cap (success .undef)}
  | v::vs => return {u with promises := ← pause w.promises x cap (index+1) v vs}

def ancestors (db : Code) (g : Graph) (w : World) (x : String) : Option World := do
  let s ← collect g ((db.length+1)^2+1) w.active (g.parents x)
  let u := {(w.finish x) with active := {s with ready := []}}
  launch db u (sequence g s)

structure Wakes (db : Code) (g : Graph) (w : World) (x : String) (s : ModuleAncestors.State)
    (t : World) : Prop where
  gathered : Gathers g w.active (g.parents x) s
  launched : Launches db {(w.finish x) with active := {s with ready := []}} (sequence g s) t

theorem woke {db g w x t} (ok : ancestors db g w x = some t) :
    ∃ s, Wakes db g w x s t := by
  obtain ⟨s,collected,ran⟩ := Objects.Assign.bind_some_iff.mp ok
  exact ⟨s,ModuleAncestors.gathered collected,launched ran⟩

theorem Wakes.criteria {db g w x s t} (h : Wakes db g w x s t)
    (fresh : w.active.ready = []) (y : String) :
    y ∈ sequence g s ↔ y ∈ g.order ∧ w.active.pending y ≠ 0 ∧ s.pending y = 0 :=
  h.gathered.selected fresh y

def World.pop (w : World) (jobs : List (Async.Job Job)) :=
  {w with promises := {w.promises with queue := jobs}}

def react (db : Code) (g : Graph) (w : World) : Async.Job Job → Option World
  | (.resume x cap i rest,.fulfilled (.scalar _)) => resume w x cap i rest
  | (.complete x,.fulfilled (.scalar .undef)) => ancestors db g w x
  | _ => none

def drain (db : Code) (g : Graph) : Nat → World → Option World
  | 0,_ => none
  | fuel+1,w => match w.promises.queue with
    | [] => some w
    | job :: jobs => do drain db g fuel (← react db g (w.pop jobs) job)

inductive Drains (db : Code) (g : Graph) : World → World → Prop where
  | done : w.promises.queue = [] → Drains db g w w
  | step : w.promises.queue = job :: jobs → react db g (w.pop jobs) job = some u →
      Drains db g u t → Drains db g w t

theorem drained {db g fuel w t} (ok : drain db g fuel w = some t) : Drains db g w t := by
  induction fuel generalizing w with
  | zero => cases ok
  | succ fuel ih =>
    cases q : w.promises.queue with
    | nil => rw [drain,q] at ok; cases ok; exact .done q
    | cons job jobs =>
      rw [drain,q] at ok
      obtain ⟨u,step,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .step q step (ih ok)

end JsProof.Test262.ModuleTraversal
