import FlowLinearChange
import FlowLinearFrame
import FlowPromiseNative
import Test262AsyncThenableCall

/-! Lift native resolver, capability creation and subscription plans into
the thenable experiment. The private callback table and event history are
preserved by changes to the Promise world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncThenableComposition
open PromiseMethod (Pair World Job)
open Async (Outcome)
open Flow.Linear (Code effect store store_then store_bind store_read store_write store_fetch
  store_prefix store_continue store_test fetch insist modify_eq update_eq)

abbrev Frame := AsyncThenable.State
abbrev Task := Code Frame
abbrev Command := Task Unit
abbrev File := AsyncThenable.File
abbrev mutate := @Flow.Linear.modify Frame
abbrev changeWorld := @Flow.Linear.update World

def world : Flow.Linear.Projection World Frame :=
  Flow.Linear.projection AsyncThenable.State.world AsyncThenable.State.replace
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def grant : Task Pair := world.lift id PromiseNative.grant

theorem grant_eq (s : Frame) :
    effect grant s = some (s.world.fresh,s.replace s.world.allocate) := by
  rw [grant,Flow.Linear.lift_eq,PromiseNative.grant_eq]; rfl

def attempt (cap : Pair) (out : Outcome) : Command :=
  world.lift id (PromiseNative.attempt cap out)

theorem attempt_eq (cap : Pair) (out : Outcome) (s : Frame) :
    store (attempt cap out) s = s.attempt cap out := by
  rw [attempt,Flow.Linear.lift_store,PromiseNative.attempt_eq,AsyncThenable.State.attempt]
  change (s.world.attempt cap out).map _ = _
  cases s.world.attempt cap out <;> rfl

def listen (src : Nat) (cb : AsyncThenable.Callback) : Command :=
  grant.bind fun target =>
    (world.lift id (PromiseNative.listen src target.dest (AsyncThenable.reaction target))).bind
      fun _ => mutate fun t => {t with callbacks := (target,cb) :: t.callbacks}

theorem listen_eq (src : Nat) (cb : AsyncThenable.Callback) (s : Frame) :
    store (listen src cb) s = s.listen src cb := by
  rw [listen,store_continue (grant_eq _),store_then,Flow.Linear.lift_store,
    PromiseNative.listen_eq,AsyncThenable.State.listen]
  change ((s.world.allocate.listen src s.world.fresh.dest
    (AsyncThenable.reaction s.world.fresh)).map _ >>= _) = _
  dsimp only
  cases s.world.allocate.listen src s.world.fresh.dest (AsyncThenable.reaction s.world.fresh) <;> rfl

def request (cap : Pair) (out : Outcome) : Command :=
  .read fun s => (attempt cap out).bind fun _ =>
    mutate fun t => t.log (.request cap out (s.world.claimed.contains cap.token))

theorem request_eq (cap : Pair) (out : Outcome) (s : Frame) :
    store (request cap out) s = s.request cap out := by
  rw [request,store_read,store_then,attempt_eq]
  rfl

def push (n : Nat) : Command :=
  (world.lift id (changeWorld fun w =>
    w.append {} (.literal (.number (Values.Number.ofNat n))))).bind
      fun _ => mutate fun t => t.log (.push n)

theorem push_eq (n : Nat) (s : Frame) : store (push n) s = s.push n := by
  rw [push,store_then,Flow.Linear.lift_store,changeWorld,update_eq,AsyncThenable.State.push]
  change ((s.world.append {} (.literal (.number (Values.Number.ofNat n)))).map _ >>= _) = _
  cases s.world.append {} (.literal (.number (Values.Number.ofNat n))) <;> rfl

end JsProof.Test262.AsyncThenableComposition
