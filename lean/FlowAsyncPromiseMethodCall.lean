import FlowAsyncPromiseMethodResolution

/-! Executor instructions and custom then bodies run in program order.
    An explicit raise attempts a rejection and skips the remaining list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethod (Call Head)

def calls (cap : Pair) (receiver : Option Async.Value) : List Call → Small Unit
  | [] => .done ()
  | .raise x :: _ => invoke cap true x
  | .test op :: xs =>
    (update fun s => s.verify op).bind fun _ => calls cap receiver xs
  | .receiver x :: xs =>
    (update fun s => s.verifyReceiver receiver x).bind fun _ => calls cap receiver xs
  | .save name reject :: xs =>
    (update fun s => s.put name (.resolver cap reject)).bind fun _ => calls cap receiver xs
  | .push x :: xs =>
    (update fun s => s.append {} x).bind fun _ => calls cap receiver xs
  | .invoke reject x :: xs =>
    (invoke cap reject x).bind fun _ => calls cap receiver xs

def immediate (reject : Bool) (v : Async.Value) : Small Nat :=
  .read fun s =>
    let create := Flow.Plan.write s.allocate <|
      (attempt s.fresh (Async.outcome reject v)).bind fun _ => .done s.fresh.dest
    match reject,v with
    | false,.promise id => .done id
    | _,_ => create

def start : Head → Small Nat
  | .existing name => .read fun s =>
    match s.read name with
    | some (.promise id) => .done id
    | _ => .blocked "expected a promise"
  | .immediate reject x => (evaluate {} x).bind (immediate reject)
  | .construct body => .read fun s => .write s.allocate <|
    (calls s.fresh none body).bind fun _ => .done s.fresh.dest

theorem calls_exact (s : World) (cap : Pair) (receiver : Option Async.Value) (xs : List Call) :
    Changes (calls cap receiver xs) s (PromiseMethod.calls cap receiver s xs) := by
  induction xs generalizing s with
  | nil => exact Changes.done
  | cons x xs ih =>
    cases x with
    | raise => exact invoke_exact _ _ _ _
    | invoke =>
      rw [calls,PromiseMethod.calls]
      exact Changes.thenDo (invoke_exact _ _ _ _) ih
    | test | receiver | save | push =>
      rw [calls,PromiseMethod.calls]
      exact Changes.thenDo (Changes.update _) ih

theorem immediate_exact (s : World) (reject : Bool) (v : Async.Value) :
    Gives (immediate reject v) s (PromiseMethod.immediate s reject v) := by
  apply Gives.read
  cases reject <;> cases v
  all_goals first
    | exact Gives.done
    | exact Gives.write (Changes.yielding (attempt_exact _ _ _)
        (f := fun t => some (s.fresh.dest,t)) fun _ => Gives.done)

theorem start_exact (s : World) (h : Head) :
    Gives (start h) s (PromiseMethod.start s h) := by
  cases h with
  | existing name =>
    apply Gives.read
    rw [PromiseMethod.start]
    cases s.read name with
    | none => exact Gives.fail
    | some v => cases v <;> first | exact Gives.done | exact Gives.fail
  | immediate =>
    rw [start,PromiseMethod.start]
    apply Gives.bind (evaluate_exact _ _ _)
    exact fun _ _ => immediate_exact _ _ _
  | construct =>
    apply Gives.read
    apply Gives.write
    exact Changes.yielding (calls_exact _ _ _ _) (f := fun t => some (s.fresh.dest,t))
      fun _ => Gives.done

end JsProof.Test262.PromiseMethodComposition
