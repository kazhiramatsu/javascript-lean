import Test262AsyncDisposeBody

/-!
The PromiseResolve branch accepts a native promise of this realm.
It never calls a user's .then synchronously. Each rejected reason is
passed through unchanged, even when the return value is ignored.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

open Iteration.AsyncDispose (Requested request request_iff)

/-- The positive continuation ignores its argument. The negative
continuation is absent, so the reaction forwards the original throw. -/
def project : Async.Outcome → Async.Outcome
  | .fulfilled _ => success
  | .rejected err => .rejected err

def finish (dst : Nat) : Outcome Data (Option V) → Option World
  | (.throwValue (.object id),h) => settle h dst (.rejected (.object id))
  | (.normal none,h) => settle h dst success
  | (.normal (some (.object id)),h) => do
      let src ← native h id
      guard (getValue h id (key "constructor") = some (.object promiseCtor))
      subscribe h src (.unwrap dst)
  | _ => none

def launch (p : Plan) (h : World) : Option (Cap × World) := do
  let (c,s) := allocate h
  let out ← request (hooks p) s p.receiver
  return (c,← finish c.promise out)

def Launched (p : Plan) (h : World) (c : Cap) (t : World) :=
  ∃ s out, allocate h = (c,s) ∧ Requested (hooks p) s p.receiver out ∧
    finish c.promise out = some t

theorem launch_iff {p h c t} : launch p h = some (c,t) ↔ Launched p h c t := by
  constructor
  · intro ok
    rw [launch] at ok
    cases eq : allocate h with
    | mk cap s =>
      rw [eq] at ok
      obtain ⟨out,ran,rest⟩ := unpack ok
      obtain ⟨u,done,last⟩ := unpack rest
      cases last
      exact ⟨_,_,eq,request_iff.mp ran,done⟩
  · rintro ⟨s,out,first,ran,done⟩
    rw [launch,first]
    dsimp only
    rw [request_iff.mpr ran]
    change (finish c.promise out >>= _) = _
    rw [done];rfl

theorem wrapped {s id src out}
    (recognized : native s id = some src)
    (ctor : getValue s id (key "constructor") = some (.object promiseCtor))
    (already : s.extra.tasks.lookup src = some (.settled out)) (dst : Nat) :
    finish dst (.normal (some (.object id)),s) =
      some (withTasks s {s.extra.tasks with
        queue:=List.append s.extra.tasks.queue [(.unwrap dst,out)]
        unhandled:=s.extra.tasks.unhandled.erase src}) := by
  rw [finish,recognized,ctor]
  change subscribe s src (.unwrap dst) = _
  rw [subscribe,Async.State.subscribe_settled already]
  rfl

theorem deliver {s : World} {id ks}
    (pending : s.extra.tasks.lookup id = some (.pending ks)) (out : Async.Outcome) :
    ∃ t, settle s id (project out) = some t ∧ t.nodes = s.nodes ∧
      t.extra.tasks.lookup id = some (.settled (project out)) ∧
      t.extra.tasks.queue = List.append s.extra.tasks.queue (Async.jobs ks (project out)) := by
  rw [settle,Async.State.settle_pending pending (project out) (by cases out <;> rfl)]
  exact ⟨_,rfl,rfl,s.extra.tasks.put_here _ _,rfl⟩

theorem discarded (v : Async.Value) : project (.fulfilled v) = success := rfl

theorem same_reason (e : Async.Value) : project (.rejected e) = .rejected e := rfl

end JsProof.Test262.AsyncDispose
