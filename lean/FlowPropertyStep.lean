import FlowLinear
import RegExpProperty

/-!
A forward Unicode atom consumes exactly its encoding. Reading the two
leading units is sufficient even when an isolated surrogate occurs at
the start or end. This avoids scanning the length of every suffix.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.RegExp.Property.FlowMatch
open Values Flow Flow.Linear
variable {a : Atom} {s t r : Text}

def peek (input : Text) : Option Nat :=
  Text.codePointAt (input.take 2) 0

theorem peek_eq (input : Text) : peek input = Text.codePointAt input 0 := by
  cases input with
  | nil => rfl
  | cons u tail =>
    cases tail with
    | nil => rfl
    | cons v rest =>
      have first : Text.unitAt (u :: v :: rest) 0 = some u := rfl
      have second : Text.unitAt (u :: v :: rest) (0 + 1) = some v := rfl
      rw [Text.codePointAt, first, second]
      rfl

def advance (atom : Atom) (input : Text) : Option Text := do
  let n ← peek input
  let enc := Text.encode n
  if input.take enc.length = enc ∧ n < 0x110000 ∧ atom.table.contains n = !atom.negative
    then some (input.drop enc.length)
    else none

theorem advance_iff : advance a s = some t ↔ Consume a s t := by
  constructor
  · intro ok
    rw [advance,peek_eq] at ok
    cases h : Text.codePointAt s 0 with
    | none => rw [h] at ok; cases ok
    | some n =>
      rw [h, Option.bind_eq_bind, Option.bind_some] at ok
      dsimp only at ok
      split at ok
      · next good =>
        have eq := List.take_append_drop (Text.encode n).length s
        rw [good.1] at eq
        cases ok
        have read : Text.codePointAt (Text.encode n ++ s.drop (Text.encode n).length) 0 =
            some n := by rw [eq,h]
        have got := Consume.one (a := a) read good.2
        rw [eq] at got
        exact got
      · cases ok
  · intro one
    cases one with
    | @one n rest point included =>
      rw [advance,peek_eq,point,Option.bind_eq_bind,Option.bind_some]
      dsimp only
      rw [List.take_left, List.drop_left, ite_eq_left ⟨rfl,included⟩]

theorem unique (x : Consume a s t) (y : Consume a s r) : t = r :=
  Option.some.inj ((advance_iff.mpr x).symm.trans (advance_iff.mpr y))

def step (atom : Atom) : Code Text Bool :=
  .read fun input => match advance atom input with
    | some rest => .write rest (.done true)
    | none => .done false

theorem step_iff : Runs machine (step a) s true t ↔ Consume a s t := by
  rw [runs_iff,← advance_iff,step,effect]
  cases advance a s <;> simp only [effect,Option.some.injEq,Prod.mk.injEq,true_and,
    Bool.false_eq_true, false_and, reduceCtorEq]

theorem rejection : Runs machine (step a) s false s ↔ ∀ rest, ¬ Consume a s rest := by
  constructor
  · intro miss rest accepted
    rw [runs_iff,step,effect,advance_iff.mpr accepted] at miss
    cases miss
  · intro miss
    rw [runs_iff,step,effect]
    cases h : advance a s with
    | none => rfl
    | some rest => exact (miss rest (advance_iff.mp h)).elim

end JsProof.RegExp.Property.FlowMatch
