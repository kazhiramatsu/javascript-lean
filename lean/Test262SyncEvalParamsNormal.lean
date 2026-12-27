import Test262SyncEvalParamsCall

/-!
The closure call is made only after the first successful check and only if the second assertion is present. A wrong count fails after the increment. The type and value assertions distinguish a string from a function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
def Cell.view (typeOf : Bool) (v : Cell) : Cell :=
  if typeOf then match v with
    | .function => .text (literal "function")
    | .text _ => .text (literal "string")
    | .undefined => .text (literal "undefined")
    | .unmapped => .text (literal "object")
    | .pending => .pending
  else v

inductive Stop where
  | first | closure | total | complete
  deriving Repr, DecidableEq

structure Receipt where
  observed : Cell
  called : Option Cell
  count : Nat
  stop : Stop
  deriving Repr

def afterCount (v : Cell) (called : Option Cell) (n : Nat) : Receipt :=
  let count := 0 + 1
  ⟨v,called,count,if count = n then .complete else .total⟩

def Block.attempt (b : Block) (raw : Cell) (saved : Option Cell) : Option Receipt := do
  let v := raw.view b.typeOf
  if v ≠ .text b.expected then return ⟨v,none,0,.first⟩
  if let some expected := b.saved then
    let answer ← saved
    if answer ≠ .text expected then return ⟨v,some answer,0,.closure⟩
    return afterCount v (some answer) b.total
  return afterCount v none b.total

def Block.run (b : Block) (s : Store) : Option Receipt := do
  let state := s.enter b.binding
  let first ← state.read bodyChain
  b.attempt first state.invoke

def Block.count (b : Block) (v : Cell) (save : Bool) : Option Receipt :=
  b.attempt (b.binding.shadows v) (if save then some v else none)

theorem Block.ran (b : Block) (g : Global) (v : Cell) (save : Bool) :
    b.run (scope g v save) = b.count v save := by
  have result := body_lookup g v save b.binding
  unfold run
  dsimp only
  rw [result.1,result.2.1]
  rfl

def Block.Expected (b : Block) (raw : Cell) (saved : Option Cell) : Prop :=
  raw.view b.typeOf = .text b.expected ∧
  (∀ text, b.saved = some text → saved = some (.text text)) ∧ b.total = 1

def Receipt.Accepted (r : Receipt) : Prop := r.stop = .complete

theorem advanced (v : Cell) (called : Option Cell) (n : Nat) :
    (afterCount v called n).Accepted ↔ n = 1 := by
  unfold Receipt.Accepted afterCount
  by_cases h : 1 = n
  · cases h; exact ⟨fun _ => rfl,fun _ => rfl⟩
  · constructor
    · intro bad
      change (if 1 = n then Stop.complete else .total) = .complete at bad
      rw [ite_eq_right h] at bad
      cases bad
    · intro same; exact False.elim (h same.symm)

theorem advanced_shape (v : Cell) (called : Option Cell) (n : Nat) :
    (afterCount v called n).count = 1 ∧ (afterCount v called n).called = called := ⟨rfl,rfl⟩

end JsProof.Test262.SyncEvalParams
