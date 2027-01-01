import FlowLinearFrame
import FlowPromiseNative
import Test262AsyncPromiseFinallyNotice

/-!
Invoke each constructor before allocation and tag the exact slot it
created. PromiseResolve with a matching constructor returns the saved
slot and does not increment the constructor count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseFinallyComposition
open AsyncPromiseFinally
open PromiseMethod (World Job Pair)
open Async (Outcome)
open Flow.Linear (effect store expansion fetch insist)


abbrev Code := Flow.Linear.Code State

def world : Flow.Linear.Projection World State :=
  Flow.Linear.projection State.world State.replace
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def attempt (cap : Pair) (r : Outcome) : Code Unit :=
  world.lift id (PromiseNative.attempt cap r)

theorem attempt_eq (cap : Pair) (r : Outcome) (s : State) :
    store (attempt cap r) s = s.attempt cap r := by
  rw [attempt,Flow.Linear.lifted world (PromiseNative.attempt_eq cap r),State.attempt]
  change (s.world.attempt cap r).map _ = _
  cases s.world.attempt cap r <;> rfl

def construct (family : Constructor) (cause : Cause) : Code Pair :=
  .read fun s =>
    let count := match family with
      | .counted => s.count + 1
      | _ => s.count
    .write {s with count} <|
      (world.lift id PromiseNative.grant).bind fun cap => .read fun t =>
        .write {t with allocations := t.allocations ++ [⟨cap.dest,family,cause⟩]} (.done cap)

theorem construct_eq (family : Constructor) (cause : Cause) (s : State) :
    effect (construct family cause) s = some (s.world.fresh,constructPromise s family cause) := by
  rw [construct,effect,effect,Flow.Linear.sequence,Flow.Linear.lift_eq,PromiseNative.grant_eq]
  rfl

def beginWith (family : Constructor) (cause : Cause) (r : Outcome) : Code Nat :=
  (construct family cause).bind fun cap => (attempt cap r).bind fun _ => .done cap.dest

theorem beginWith_eq (family : Constructor) (cause : Cause) (r : Outcome) (s : State) :
    effect (beginWith family cause r) s = immediate s family cause r := by
  rw [beginWith,Flow.Linear.sequence,construct_eq,immediate]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,attempt_eq,State.attempt]
  cases (constructPromise s family cause).world.attempt s.world.fresh r <;> rfl

def coerce (family : Constructor) (v : Async.Value) : Code Nat :=
  match v with
  | .promise id => .read fun s => insist (s.constructorOf id == some family) (.done id)
  | _ => beginWith family .cleanup (.fulfilled v)

theorem coerce_eq (family : Constructor) (v : Async.Value) (s : State) :
    effect (coerce family v) s = promiseResolve s family v := by
  cases v with
  | promise id =>
    rw [coerce,effect,promiseResolve]
    cases (s.constructorOf id == some family) <;> rfl
  | _ => exact beginWith_eq ..

theorem same_slot (s : State) (family : Constructor) (id : Nat)
    (known : s.constructorOf id = some family) :
    Flow.VM.Trace expansion (Flow.VM.start (coerce family (.promise id)) s)
      (Flow.VM.start (.done id) s) := by
  rw [Flow.Linear.trace_iff,coerce_eq]
  exact reuse_same s family id known

end JsProof.Test262.AsyncPromiseFinallyComposition
