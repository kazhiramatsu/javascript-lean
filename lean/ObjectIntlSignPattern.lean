import ObjectIntlSignSettings
import ObjectIntlRoundCompose

/-!
ECMA-402 §§16.5.3 and 16.5.11. Compute the category after rounding to the
formatter's actual grid. Treat NaN as positive zero for pattern selection
only. Its displayed glyph still comes from the locale's NaN field.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Sign
open Round (Decimal Raw Body)

structure Category where
  minus : Bool
  zero : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Pattern where
  | zero | positive | negative
  deriving Repr, Lean.ToExpr, DecidableEq

def pick (d : Display) (c : Category) : Pattern :=
  match d with
  | .never => .zero
  | .auto => if c.minus then .negative else .zero
  | .always => if c.minus then .negative else .positive
  | .exceptZero => if c.zero then .zero else if c.minus then .negative else .positive
  | .negative => if c.minus && !c.zero then .negative else .zero

theorem chosenNegative (d : Display) (c : Category) :
    pick d c = .negative ↔ c.minus = true ∧
      (d = .auto ∨ d = .always ∨ ((d = .negative ∨ d = .exceptZero) ∧ c.zero = false)) := by
  obtain ⟨m,z⟩ := c
  cases d <;> cases m <;> cases z <;> decide

theorem chosenPositive (d : Display) (c : Category) :
    pick d c = .positive ↔ c.minus = false ∧
      (d = .always ∨ (d = .exceptZero ∧ c.zero = false)) := by
  obtain ⟨m,z⟩ := c
  cases d <;> cases m <;> cases z <;> decide

def raw (s : Style) (x : Decimal) := Round.fixedAt .halfExpand x s.limits 1
def category (s : Style) : Operand → Category
  | .finite b n => ⟨b,decide ((raw s (n.decimal b)).digits = 0)⟩
  | .infinity b => ⟨b,false⟩
  | .nan => ⟨false,true⟩

theorem tinyNegative (s : Style) : category s (.finite true .tiny) = ⟨true,true⟩ := by
  cases s <;> rfl

theorem nonzero_collapses (s : Style) :
    (Magnitude.tiny.decimal true).coefficient ≠ 0 ∧
    pick .auto (category s (.finite true .tiny)) = .negative ∧
    pick .negative (category s (.finite true .tiny)) = .zero ∧
    pick .exceptZero (category s (.finite true .tiny)) = .zero := by
  rw [tinyNegative]
  exact ⟨by decide,rfl,rfl,rfl⟩

structure DigitsReady (s : Style) (x : Decimal) : Prop where
  nearest : Round.Rounded .halfExpand x s.slots (raw s x)
  wellFormed : ((raw s x).layout 1 false).WellFormed
  noGrouping : ((raw s x).layout 1 false).whole.length ≤ 3

theorem ready (s : Style) (b : Bool) (n : Magnitude) :
    DigitsReady s (n.decimal b) := by
  refine ⟨.fraction (Round.fixedDone _ _ _ (Nat.succ_pos 0)),Round.Body.sound ?_,?_⟩
  · cases s <;> cases n <;> cases b <;> rfl
  · apply of_decide_eq_true
    cases s <;> cases n <;> cases b <;> rfl

end JsProof.Objects.Intl.Sign
