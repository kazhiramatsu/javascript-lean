import FlowDynamicActiveRequest
import Test262DynamicAwaitLiteral

/-!
An awaited literal creates a distinct task. Subscription can precede
or follow settlement. Both schedules consume exactly one delivery,
preserving the surrounding caller even in a nonempty batch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AwaitLiteral
open Test262 Test262.DynamicAwaitLiteral
open DynamicActive (Batch Tasks)
open DynamicActiveComposition (Code capability capability_eq)
open Flow (Runs)
open Flow.Linear (effect fetch machine)
open Async (Outcome)
open Values (Text)
variable {W A : Type} {x y : W} {b t : Batch} {r out : Outcome}
  {path : Text} {early : Bool}

def tick (update : Tasks → Option Tasks) (next : Code W A) : Code W A :=
  .read fun (x,b) => fetch (update b.tasks) fun e => .write (x,{b with tasks := e}) next

theorem tick_eq (u : Tasks → Option Tasks) (k : Code W A) (x : W) (b : Batch) :
    effect (tick u k) (x,b) =
      (u b.tasks >>= fun e => effect k (x,{b with tasks := e})) := by
  rw [tick,effect]
  dsimp only
  cases u b.tasks <;> rfl

def publish (id : Nat) (early : Bool) (r : Outcome) (k : Code W A) : Code W A :=
  let settle := fun (e : Tasks) => e.settle id r
  let attach := fun (e : Tasks) => e.subscribe id ()
  if early then tick settle (tick attach k) else tick attach (tick settle k)

theorem publish_eq (id : Nat) (early : Bool) (r : Outcome) (k : Code W A) (x : W) (b : Batch) :
    effect (publish id early r k) (x,b) =
      (DynamicStreams.rendezvous b.tasks id early () r >>=
        fun e => effect k (x,{b with tasks := e})) := by
  cases early with
  | true =>
    change effect (tick (fun e => e.settle id r) _) _ =
      ((b.tasks.settle id r >>= fun e => e.subscribe id ()) >>=
        fun e => effect k (x,{b with tasks := e}))
    rw [tick_eq]
    cases b.tasks.settle id r with
    | none => rfl
    | some e => exact tick_eq (fun q => q.subscribe id ()) k x {b with tasks := e}
  | false =>
    change effect (tick (fun e => e.subscribe id ()) _) _ =
      ((b.tasks.subscribe id () >>= fun e => e.settle id r) >>=
        fun e => effect k (x,{b with tasks := e}))
    rw [tick_eq]
    cases b.tasks.subscribe id () with
    | none => rfl
    | some e => exact tick_eq (fun q => q.settle id r) k x {b with tasks := e}

def receive : Code W Outcome :=
  .read fun (x,b) =>
    match b.tasks.queue with
    | [((),out)] => .write (x,{b with tasks := {b.tasks with queue := []}}) (.done out)
    | _ => .blocked "expected a single await reaction"

def waitFor (path : Text) (early : Bool) (r : Outcome) : Code W Outcome :=
  (capability (.literal path) false).bind fun id => publish id early r receive

theorem wait_eq (x : W) (b : Batch) :
    effect (waitFor path early r) (x,b) =
      (DynamicAwaitLiteral.wait b path early r).map (fun result => (result.2,x,result.1)) := by
  rw [waitFor,Flow.Linear.sequence,capability_eq,DynamicAwaitLiteral.wait,
    DynamicActive.dispatched]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [publish_eq]
  cases DynamicStreams.rendezvous (DynamicActive.submit (.literal path) b).2.tasks
      (DynamicActive.submit (.literal path) b).1 early () r with
  | none => rfl
  | some e =>
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [receive,effect]
    dsimp only
    cases e.queue with
    | nil => rfl
    | cons item rest => cases item; cases rest <;> rfl

theorem wait_iff :
    Runs machine (waitFor path early r) (x,b) out (y,t) ↔
      DynamicAwaitLiteral.wait b path early r = some (t,out) ∧ x = y := by
  rw [Flow.Linear.runs_iff,wait_eq]
  cases DynamicAwaitLiteral.wait b path early r with
  | none => exact ⟨fun bad => (nomatch bad),fun bad => nomatch bad.1⟩
  | some pair =>
    cases pair
    exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
      fun ⟨eq,same⟩ => by cases eq; cases same; rfl⟩

end JsProof.JSCert.Registered.AwaitLiteral
