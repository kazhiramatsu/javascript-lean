import FlowAsyncPromiseMixedStart
import FlowAsyncPromiseInputsRecords
import Test262AsyncPromiseMixedWatch

/-!
AggregateError.errors.join("") traverses input order. A receiver row
must contain a rejection with a text reason. Promise.allSettled shares
the per-index status and value checks of the input observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseMixedComposition
open AsyncPromiseMixed
open AsyncPromiseOrder (State Listener Entry Group Rows)
open AsyncPromiseOrderComposition (Code lift lift_eq lift_store)
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist store)

open Values (Text)

def text (rows : Rows) (i : Nat) : Nat → Small Text
  | 0 => .done []
  | n+1 => .read fun _ =>
    match PromiseMethod.lookup i rows with
    | some (.rejected (.scalar (.text x))) =>
      (text rows (i+1) n).bind fun rest => .done (x ++ rest)
    | _ => .blocked "a text rejection is required"

def pureRead {A : Type} (x : Option A) (w : World) := x.map (fun a => (a,w))

theorem text_eq (xs : Rows) (i n : Nat) (w : World) :
    effect (text xs i n) w = pureRead (errors xs i n) w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [text,effect,errors]
    cases PromiseMethod.lookup i xs with
    | none => rfl
    | some r =>
      cases r with
      | fulfilled => rfl
      | rejected v =>
        cases v with
        | scalar d =>
          cases d with
          | text x =>
            dsimp only [Option.bind_eq_bind,Option.bind]
            rw [Flow.Linear.sequence,ih]
            cases errors xs (i+1) n <;> rfl
          | _ => rfl
        | _ => rfl

theorem text_iff {xs : Rows} {i n : Nat} {w : World} {reason : Text} :
    Flow.Runs machine (text xs i n) w reason w ↔ Joined xs i n reason := by
  rw [Flow.Linear.runs_iff,text_eq,← errors_iff]
  cases errors xs i n with
  | none => constructor <;> intro h <;> cases h
  | some x => constructor <;> intro h <;> cases h <;> rfl

def assertions (f : File) (g : Group) (s : State) (r : Outcome) : Small (List Bool) :=
  match f.watch with
  | .same x => .done [decide (r = .fulfilled (.scalar x.value))]
  | .joined _ expected =>
    insist (g.op == .any && decide (r = .rejected g.value)) <|
      (text (s.rows g) 0 g.count).bind fun t =>
        .done [g.count == f.values.length,decide (t = expected)]
  | .records specs =>
    insist (s.world.helpers && g.op == .allSettled && decide (r = .fulfilled g.value)) <|
      if g.count == specs.length then
        (AsyncPromiseInputsComposition.rows s.world (s.rows g) 0 specs).bind fun b => .done [b]
      else .done [false]

theorem assertions_eq (f : File) (g : Group) (s : State) (r : Outcome) (w : World) :
    effect (assertions f g s r) w = pureRead (inspect f g s r) w := by
  rw [assertions,inspect]
  cases f.watch with
  | same => rfl
  | joined _ expected =>
    dsimp only
    cases g.op == .any && decide (r = .rejected g.value) with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl,Flow.Linear.sequence,text_eq]
      cases errors (s.rows g) 0 g.count <;> rfl
  | records specs =>
    dsimp only
    cases s.world.helpers && g.op == .allSettled && decide (r = .fulfilled g.value) with
    | false => rfl
    | true =>
      rw [insist,ite_eq_left rfl]
      cases g.count == specs.length with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl,Flow.Linear.sequence,AsyncPromiseInputsComposition.rows_eq]
        cases AsyncPromiseInputs.records s.world (s.rows g) 0 specs <;> rfl

end JsProof.Test262.AsyncPromiseMixedComposition
