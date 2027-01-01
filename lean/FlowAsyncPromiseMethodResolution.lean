import FlowAsyncPromiseMethodState

/-! Claim a resolving pair before inspecting the resolution. A getter
    that throws settles immediately. A callable then queues a later job.
    Evaluating an argument can have effects even on a repeated call. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethod (Frame)

def evaluate (f : Frame) (x : PromiseMethod.Expr) : Small Async.Value :=
  .action (fun s => s.eval f x) "unbound promise expression"

def settle (id : Nat) (r : Outcome) : Small Unit :=
  update fun s => s.settle id r

def readThen (id : Nat) (v : Async.Value) : Small Unit :=
  .read fun s => .write (s.log (.get v)) <|
    match s.getThen v with
    | .none => settle id (.fulfilled v)
    | .accessor x => (evaluate {} x).bind fun e => settle id (.rejected e)
    | .callable m => change fun t => t.defer id v m

def finish (id : Nat) : Outcome → Small Unit
  | .rejected e => settle id (.rejected e)
  | .fulfilled v =>
    if v = .promise id then .read fun s =>
      .write (s.newTypeError id) (settle id (.rejected (.object s.nextObject)))
    else match v with
      | .scalar _ => settle id (.fulfilled v)
      | _ => readThen id v

def attempt (cap : Pair) (r : Outcome) : Small Unit :=
  .read fun s => if s.claimed.contains cap.token then .done ()
    else .write (s.claim cap r) (finish cap.dest r)

def invoke (cap : Pair) (reject : Bool) (x : PromiseMethod.Expr) : Small Unit :=
  (evaluate {} x).bind fun v => attempt cap (Async.outcome reject v)

theorem evaluate_exact (s : World) (f : Frame) (x : PromiseMethod.Expr) :
    Gives (evaluate f x) s (s.eval f x) := Gives.action _ _

theorem settle_exact (s : World) (id : Nat) (r : Outcome) :
    Changes (settle id r) s (s.settle id r) := Changes.update _

theorem readThen_exact (s : World) (id : Nat) (v : Async.Value) :
    Changes (readThen id v) s (s.readThen id v) := by
  apply Changes.read
  apply Changes.write
  unfold World.readThen
  cases s.getThen v with
  | none => exact settle_exact _ _ _
  | accessor =>
    apply Gives.thenDo (evaluate_exact _ _ _)
    intro a t
    exact settle_exact _ _ _
  | callable => exact Changes.change _

theorem finish_exact (s : World) (id : Nat) (r : Outcome) :
    Changes (finish id r) s (s.finish id r) := by
  cases r with
  | rejected => exact settle_exact _ _ _
  | fulfilled v =>
    cases v with
    | scalar => exact settle_exact _ _ _
    | object | testError => exact readThen_exact _ _ _
    | promise j =>
      rw [finish,World.finish]
      all_goals try exact fun _ bad => by cases bad
      by_cases h : Async.Value.promise j = .promise id
      · rw [ite_eq_left h,ite_eq_left h]
        exact Changes.read (Changes.write (settle_exact _ _ _))
      · rw [ite_eq_right h,ite_eq_right h]
        exact readThen_exact _ _ _

theorem attempt_exact (s : World) (cap : Pair) (r : Outcome) :
    Changes (attempt cap r) s (s.attempt cap r) := by
  apply Changes.read
  unfold World.attempt
  cases s.claimed.contains cap.token
  · exact Changes.write (finish_exact _ _ _)
  · exact Changes.done

theorem invoke_exact (s : World) (cap : Pair) (reject : Bool) (x : PromiseMethod.Expr) :
    Changes (invoke cap reject x) s (s.invoke cap reject x) := by
  unfold invoke World.invoke
  apply Gives.thenDo (evaluate_exact _ _ _)
  intro v t
  exact attempt_exact _ _ _

end JsProof.Test262.PromiseMethodComposition
