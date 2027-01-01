import FlowAsyncPromiseOrderAccess
import FlowPromiseNativeGroup

/-!
One reservation per group. For each argument, reuse a native promise
or resolve a new capability, then install a listener at its original
position. The empty input branch runs only after registration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseOrderComposition
open AsyncPromiseOrder
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist)


def enroll (g : Group) (i : Nat) (v : Async.Value) : Code Unit :=
  (lift (PromiseMethodComposition.immediate false v)).bind fun src =>
    listen src (.element g i)

theorem enroll_eq (g : Group) (i : Nat) (v : Async.Value) (s : State) :
    Flow.Linear.store (enroll g i v) s = s.enroll g i v := by
  rw [enroll,Flow.Linear.store_bind,lift_eq,PromiseNative.immediate_eq,State.enroll]
  cases PromiseMethod.immediate s.world false v with
  | none => rfl
  | some p =>
    obtain ⟨id,w⟩ := p
    exact listen_eq id (.element g i) (s.replace w)

def register (g : Group) (i : Nat) : List Async.Value → Code Unit
  | [] => .done ()
  | v::vs => (enroll g i v).bind fun _ => register g (i+1) vs

theorem register_eq (g : Group) (i : Nat) (vs : List Async.Value) (s : State) :
    Flow.Linear.store (register g i vs) s = AsyncPromiseOrder.register s g i vs := by
  induction vs generalizing i s with
  | nil => rfl
  | cons v vs ih =>
    rw [register,Flow.Linear.store_then,enroll_eq,AsyncPromiseOrder.register]
    cases s.enroll g i v with
    | none => rfl
    | some t => exact ih _ t

def reserve (g : Group) : Code Unit :=
  (lift PromiseNative.grant).bind fun _ =>
    .read fun s => .write
      {s with groups := g::s.groups, world := {s.world with nextObject := s.world.nextObject+1}}
      (.done ())

theorem reserve_eq (g : Group) (s : State) :
    Flow.Linear.store (reserve g) s = some (s.reserve g) := rfl

def finish (g : Group) (empty : Bool) : Code Async.Value :=
  (lift (PromiseNative.complete g (if empty then AsyncPromiseOrder.empty g else none))).bind
    fun _ => .done (.promise g.cap.dest)

theorem finish_eq (g : Group) (empty : Bool) (s : State) :
    effect (finish g empty) s =
      (complete g s.world (if empty then AsyncPromiseOrder.empty g else none)).map
        (fun w => (.promise g.cap.dest,s.replace w)) := by
  rw [finish,Flow.Linear.resume,lift_store,PromiseNative.complete_eq]
  cases complete g s.world (if empty then AsyncPromiseOrder.empty g else none) <;> rfl

def collect (op : AsyncPromiseIter.Op) (vs : List Async.Value) : Code Async.Value :=
  .read fun s =>
    let g := s.makeGroup op vs.length
    (reserve g).bind fun _ => (register g 0 vs).bind fun _ => finish g vs.isEmpty

theorem collect_eq (op : AsyncPromiseIter.Op) (vs : List Async.Value) (s : State) :
    effect (collect op vs) s = AsyncPromiseOrder.collect s op vs := by
  rw [collect,effect,AsyncPromiseOrder.collect]
  dsimp only
  rw [Flow.Linear.resume,reserve_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,register_eq]
  let g := s.makeGroup op vs.length
  cases AsyncPromiseOrder.register (s.reserve g) g 0 vs with
  | none => rfl
  | some t =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [finish_eq]
    cases complete g t.world (if vs.isEmpty then AsyncPromiseOrder.empty g else none) <;> rfl

end JsProof.Test262.AsyncPromiseOrderComposition
