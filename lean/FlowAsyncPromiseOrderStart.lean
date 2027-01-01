import FlowAsyncPromiseOrderTerm
import FlowSeries
import Test262AsyncPromiseOrderStart

/-!
Initialize and update the sequence in source order. Expression results
must be promises, even if they are discarded. The eager setup can grow
the listener pool without processing any queue entries.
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


def push (n : Nat) : Small Unit :=
  .read fun w => insist (w.array && decide (w.sequence.length < 4294967295)) <|
    let value := Async.Value.scalar (.number (Values.Number.ofNat n))
    .write {w.log (.push value) with sequence := w.sequence ++ [value]} (.done ())

theorem push_eq (n : Nat) (w : World) :
    Flow.Linear.store (push n) w = w.append {} (.literal (.number (Values.Number.ofNat n))) := by
  rw [push,Flow.Linear.store_read,World.append]
  cases (w.array && decide (w.sequence.length < 4294967295)) <;> rfl

theorem state_push_eq (n : Nat) (s : State) :
    Flow.Linear.store (lift (push n)) s = s.push n := by
  rw [lift_store,push_eq,State.push]
  cases s.world.append {} (.literal (.number (Values.Number.ofNat n))) <;> rfl

def init (first : Option Nat) : Code Unit :=
  .read fun s => insist (!s.world.array) <|
    .write (s.replace {s.world with array := true}) <|
      match first with
      | none => .done ()
      | some n => lift (push n)

theorem init_eq (first : Option Nat) (s : State) :
    Flow.Linear.store (init first) s = s.init first := by
  unfold init State.init
  rw [Flow.Linear.store_read]
  cases s.world.array with
  | true => rfl
  | false =>
    cases first with
    | none => rfl
    | some n => exact state_push_eq n (s.replace {s.world with array := true})

def save (v : Async.Value) (name : Option String) : Code Unit :=
  .read fun s =>
    match v with
    | .promise _ =>
      match name with
      | none => .done ()
      | some x =>
        insist (PromiseMethod.lookup x s.world.globals).isNone <|
          .write (s.replace (s.world.bind x (.value v))) (.done ())
    | _ => .blocked "expected promise as statement result"

theorem save_eq (v : Async.Value) (name : Option String) (s : State) :
    Flow.Linear.store (save v name) s = AsyncPromiseOrder.store s v name := by
  cases v with
  | promise id =>
    cases name with
    | none => rfl
    | some x =>
      rw [save,Flow.Linear.store_read,AsyncPromiseOrder.store]
      dsimp only
      cases PromiseMethod.lookup x s.world.globals <;> rfl
  | _ => rfl

def statement : Statement → Code Unit
  | .init n => init n
  | .push n => lift (push n)
  | .eval name x => (evaluate (evaluate leaf) x).bind fun v => save v name

theorem statement_eq (cmd : Statement) (s : State) :
    Flow.Linear.store (statement cmd) s = execute s cmd := by
  cases cmd with
  | init n => exact init_eq n s
  | push n => exact state_push_eq n s
  | eval name x =>
    rw [statement,Flow.Linear.store_bind,expression,execute]
    cases AsyncPromiseOrder.evaluate (AsyncPromiseOrder.evaluate AsyncPromiseOrder.leaf) s x with
    | none => rfl
    | some p => obtain ⟨v,t⟩ := p; exact save_eq v name t

def scriptPlan := Flow.Series.compile statement

theorem script_eq (xs : List Statement) (s : State) :
    Flow.Linear.store (scriptPlan xs) s = launch s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    change Flow.Linear.store ((statement x).bind fun _ => scriptPlan xs) s = _
    rw [Flow.Linear.store_then,statement_eq,launch]
    cases execute s x with
    | none => rfl
    | some t => exact ih t

theorem setup {xs : List Statement} {s t : State}
    (run : Flow.VM.Trace expansion (Flow.VM.start (scriptPlan xs) s)
      (Flow.VM.start (.done ()) t)) : Setup s t := by
  rw [Flow.Linear.store_trace,script_eq] at run
  exact Setup.launch run

end JsProof.Test262.AsyncPromiseOrderComposition
