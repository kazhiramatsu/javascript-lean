import Test262ModuleDeferredGather

/-!
Each accepted top-level await suspends on the native Promise.resolve(0).
The reaction that resumes the body and the one that releases parents
are distinct jobs. No other producer of jobs is admitted in this graph.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.ModuleDeferredGraph
open Values

def awaited := Async.Outcome.fulfilled (.scalar (.number (.ofNat 0)))
def ended := Async.Outcome.fulfilled (.scalar .undef)

def World.push (w : World) (v : Datum) : Option World := do
  let es ← w.events
  return {w with events := some (es ++ [v])}

def World.finish (w : World) (x : String) : World :=
  {w with finished := x :: w.finished}

abbrev Promises := Async.State Reaction

def start (s : Promises) (x : String) (after : Datum) : Option Promises := do
  let id := s.fresh
  let a ← s.alloc.subscribe id (.complete x)
  let b ← a.alloc.settle a.fresh awaited
  b.subscribe a.fresh (.resume x id after)

theorem start_queue {s : Promises} {x after t} (h : start s x after = some t) :
    t.queue = s.queue ++ [(.resume x s.fresh after,awaited)] := by
  unfold start at h
  obtain ⟨a,sub,h⟩ := Objects.Assign.bind_some_iff.mp h
  obtain ⟨b,res,h⟩ := Objects.Assign.bind_some_iff.mp h
  rw [Async.State.subscribe_pending s.allocated] at sub
  rw [Async.State.settle_pending a.allocated awaited rfl] at res
  have settled : b.lookup a.fresh = some (.settled awaited) := by
    cases res
    exact a.alloc.put_here _ _
  rw [Async.State.subscribe_settled settled] at h
  cases h
  cases res
  cases sub
  change (s.queue ++ []) ++ [(.resume x s.fresh after,awaited)] = _
  rw [List.append_nil]

def World.suspend (w : World) (x : String) (before after : Datum) : Option World := do
  let u ← w.push before
  return {u with promises := ← start u.promises x after}

/-- A parent already assigned its asynchronous evaluation order cannot
    enter its body until its last pending dependency is complete. -/
def release (w : World) : List Parent → Option World
  | [] => some w
  | m::ms => do
    if m.children.all w.finished.contains then
      release (← w.suspend m.name m.before m.after) ms
    else
      release {w with waiting := w.waiting ++ [m]} ms

def advance (w : World) (job : Reaction) (result : Async.Outcome) : Option World := do
  match job with
  | .resume x id last =>
    guard (decide (result = awaited))
    let t ← w.push last
    let .pending [.complete name] ← t.promises.lookup id | none
    guard (name == x)
    return {t with promises := ← t.promises.settle id ended}
  | .complete x =>
    guard (decide (result = ended))
    release {w.finish x with waiting := []} w.waiting

def quiet (w : World) :=
  w.waiting.isEmpty && w.promises.queue.isEmpty && w.promises.unhandled.isEmpty &&
  w.started.all w.finished.contains

def drain : Nat → World → Option World
  | 0,_ => none
  | fuel+1,w => do
    match w.promises.queue with
    | [] => guard (quiet w); return w
    | (k,v)::jobs =>
      let t ← advance {w with promises := {w.promises with queue := jobs}} k v
      drain fuel t

inductive Drains : World → World → Prop where
  | stopped : w.promises.queue = [] → quiet w = true → Drains w w
  | next : w.promises.queue = (k,v)::jobs →
      advance {w with promises := {w.promises with queue := jobs}} k v = some t →
      Drains t u → Drains w u

theorem drained {f w t} (ok : drain f w = some t) : Drains w t := by
  induction f generalizing w with
  | zero => cases ok
  | succ f ih =>
    rw [drain] at ok
    split at ok
    next h =>
      cases q : quiet w with
      | false => rw [q] at ok; cases ok
      | true => rw [q] at ok; cases ok; exact .stopped h q
    next k v jobs h =>
      obtain ⟨_,run,ok⟩ := Objects.Assign.bind_some_iff.mp ok
      exact .next h run (ih ok)

theorem Drains.completed {w v} (h : Drains w v) : quiet v = true := by
  induction h with
  | stopped _ q => exact q
  | next _ _ _ ih => exact ih

end JsProof.Test262.ModuleDeferredGraph
