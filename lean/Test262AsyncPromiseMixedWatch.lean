import Test262AsyncPromiseMixedJoin
import Test262AsyncPromiseMixedLaunch

/-!
A comparison runs on the observed arm. The helper is one logical assertion over the full ordered list, using checkSettledPromises's own-property and SameValue checks. An unhandled branch forwards the actual outcome.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseMixed
open PromiseMethod (World Pair Segment)
open AsyncPromiseOrder (State Group)
open Async (Outcome bind_some)
open AsyncPromiseInputs (records)

def rejected : Watch → Bool
  | .joined .. => true
  | _ => false

def inspect (f : File) (g : Group) (s : State) (r : Outcome) : Option (List Bool) := do
  match f.watch with
  | .same x => return [decide (r = .fulfilled (.scalar x.value))]
  | .joined _ expected =>
    guard (g.op == .any && decide (r = .rejected g.value))
    let actual ← errors (s.rows g) 0 g.count
    return [g.count == f.values.length,decide (actual = expected)]
  | .records specs =>
    guard (s.world.helpers && g.op == .allSettled && decide (r = .fulfilled g.value))
    if g.count == specs.length then
      return [← records s.world (s.rows g) 0 specs]
    return [false]

def verify (w : World) : List Bool → Outcome × World
  | [] => (Async.unitResult,w)
  | false::_ => PromiseMethod.failed w
  | true::rest => verify (w.check true) rest

def observe (f : File) (g : Group) (s : State) (r : Outcome) : Option (Outcome × World) := do
  if r.isRejection == rejected f.watch then
    let result ← inspect f g s r
    return verify (s.world.log (.argumentCount 1)) result
  match f.watch with
  | .joined unexpected _ =>
    return (Async.unitResult,(s.world.log (.argumentCount 1)).report (.scalar (.text unexpected)))
  | _ => return (r,s.world)

def watch (f : File) (c : Context) (s : State) (r : Outcome) : Option World := do
  let (out,t) ← observe f c.group s r
  t.attempt c.watcher out

theorem verify_segment (w : World) (xs : List Bool) : Segment w (verify w xs).2 := by
  induction xs generalizing w with
  | nil => exact .refl _
  | cons x xs ih =>
    cases x with
    | true => exact (Segment.check _ true).trans (ih _)
    | false => exact (Segment.check _ false).trans (Segment.object _)

theorem observation_segment {s : State} {g : Group} {r out : Outcome} {w : World} {f : File}
    (ok : observe f g s r = some (out,w)) : Segment s.world w := by
  unfold observe at ok
  have log := Segment.log s.world (.argumentCount 1) rfl (fun _ => rfl)
  split at ok
  · obtain ⟨xs,_,ok⟩ := bind_some ok
    have m := log.trans (verify_segment _ xs)
    rw [Option.some.inj ok] at m
    exact m
  · split at ok
    · cases ok; exact log.trans (Segment.report _ _)
    · cases ok; exact .refl _

theorem watch_segment {s : State} {r : Outcome} {w : World} {f : File} {c : Context}
    (ok : watch f c s r = some w) : Segment s.world w := by
  unfold watch at ok
  obtain ⟨⟨_,_⟩,called,ok⟩ := bind_some ok
  exact (observation_segment called).trans (Segment.attempt ok)

end JsProof.Test262.AsyncPromiseMixed
