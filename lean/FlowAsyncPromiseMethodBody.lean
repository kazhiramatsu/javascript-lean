import FlowAsyncPromiseMethodChain

/-! Native callbacks receive an explicit frame. Reports, assertions
    and early returns run as separate commands on the same world. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseMethodComposition
open Async (Outcome)
open PromiseMethod (World Pair Link Job)
open Flow (Runs)

open PromiseMethod (Command Frame Handler)

def test (f : Frame) (x : PromiseMethod.Test) : Small Bool :=
  .action (fun s => s.test f x) "unsupported callback comparison"

def failure : Small Outcome :=
  .read fun s =>
    let (out,t) := PromiseMethod.failed s
    .write t (.done out)

def body (f : Frame) : List Command → Small Outcome
  | [] => .done Async.unitResult
  | .exit reject x :: _ =>
    (evaluate f x).bind fun v => .done (Async.outcome reject v)
  | .report x :: xs =>
    (evaluate f x).bind fun v => .read fun t => .write (t.report v) (body f xs)
  | .assert cond :: xs =>
    (test f cond).bind fun ok =>
      if ok then .read fun t => .write (t.check true) (body f xs)
      else failure
  | .unless cond msg :: xs =>
    (test f cond).bind fun ok =>
      if ok then body f xs
      else .read fun t => .write (t.report (.scalar (.text msg))) (.done Async.unitResult)
  | .push x :: xs =>
    (update fun s => s.append f x).bind fun _ => body f xs

def callback (f : Frame) : Handler → Small Outcome
  | .absent => .blocked "missing handler"
  | .done => .read fun s => .write (s.log (.argumentCount f.arity)) <|
      .read fun t => .write (t.report f.arg) (.done Async.unitResult)
  | .callback xs => .read fun s => .write (s.log (.argumentCount f.arity)) (body f xs)

def respond (dest : Pair) (r : Outcome) : Handler → Small Unit
  | .absent => attempt dest r
  | h => (callback ⟨1,PromiseMethod.value r⟩ h).bind (attempt dest)

theorem body_exact (s : World) (f : Frame) (xs : List Command) :
    Gives (body f xs) s (PromiseMethod.body f s xs) := by
  induction xs generalizing s with
  | nil => exact Gives.done
  | cons x xs ih =>
    cases x with
    | exit =>
      rw [body,PromiseMethod.body]
      apply Gives.bind (evaluate_exact _ _ _)
      exact fun _ _ => Gives.done
    | report =>
      rw [body,PromiseMethod.body]
      apply Gives.bind (evaluate_exact _ _ _)
      exact fun _ _ => Gives.read (Gives.write (ih _))
    | assert =>
      rw [body,PromiseMethod.body]
      apply Gives.bind (Gives.action _ _)
      intro ok t
      cases ok
      · exact Gives.read (Gives.write Gives.done)
      · exact Gives.read (Gives.write (ih _))
    | «unless» =>
      rw [body,PromiseMethod.body]
      apply Gives.bind (Gives.action _ _)
      intro ok t
      cases ok
      · exact Gives.read (Gives.write Gives.done)
      · exact ih _
    | push =>
      rw [body,PromiseMethod.body]
      exact Changes.yielding (Changes.update _) ih

theorem callback_exact (s : World) (f : Frame) (h : Handler) :
    Gives (callback f h) s (PromiseMethod.callback s f h) := by
  cases h with
  | absent => exact Gives.fail
  | done => exact Gives.read (Gives.write (Gives.read (Gives.write Gives.done)))
  | callback => exact Gives.read (Gives.write (body_exact _ _ _))

theorem respond_exact (s : World) (dest : Pair) (r : Outcome) (h : Handler) :
    Changes (respond dest r h) s (PromiseMethod.respond s dest r h) := by
  cases h with
  | absent => exact attempt_exact _ _ _
  | done | callback =>
    dsimp only [respond,PromiseMethod.respond]
    apply Gives.thenDo (callback_exact _ _ _)
    exact fun _ _ => attempt_exact _ _ _

end JsProof.Test262.PromiseMethodComposition
