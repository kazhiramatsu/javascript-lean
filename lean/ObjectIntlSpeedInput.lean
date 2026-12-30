import ObjectIntlSignLocale

/-!
Fixed decimal grid of the NumberFormat unit profiles, plus the helper's
positive-one probe. Every ordinary script input rounds with at most three
fraction digits, with no grouping, and uses the 'other' unit pattern.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Speed
open Values (Text Number)
open Sign (Site Style Parts Data)
set_option exponentiation.threshold 4096

inductive Width where
  | short | narrow | long
  deriving Repr, Lean.ToExpr, DecidableEq

def Width.label : Width → String
  | .short => "short"
  | .narrow => "narrow"
  | .long => "long"

def widths : List Width := [.short,.narrow,.long]

inductive UnitName where
  | speed | meter
  deriving Repr, Lean.ToExpr, DecidableEq

def UnitName.label : UnitName → String
  | .speed => "kilometer-per-hour"
  | .meter => "meter"

inductive Sample where
  | minusBig | minusSmall | minusZero | zero | small | big | probe
  deriving Repr, Lean.ToExpr, DecidableEq

def inputs : List Sample := [.minusBig,.minusSmall,.minusZero,.zero,.small,.big]

def Sample.sign : Sample → Bool
  | .minusBig | .minusSmall | .minusZero => true
  | _ => false

def Sample.text : Sample → Text
  | .minusBig | .big => [57,56,55]
  | .minusSmall | .small => [48,46,48,48,49]
  | .probe => [49]
  | _ => [48]

def Sample.decimal (x : Sample) : Round.Decimal :=
  match x with
  | .minusBig | .big => ⟨x.sign,987,0⟩
  | .minusSmall | .small => ⟨x.sign,1,3⟩
  | .probe => ⟨false,1,0⟩
  | _ => ⟨x.sign,0,0⟩

def Sample.raw (x : Sample) := Sign.raw .plain x.decimal
def Sample.numeral (x : Sample) (site : Site) :=
  let category : Sign.Category := ⟨x.sign,decide (x.raw.digits = 0)⟩
  Sign.decorate (Sign.profile site) .plain (Sign.pick .auto category)
    (Sign.numeral (Sign.profile site) (x.raw.layout 1 false))

def Sample.singular (x : Sample) :=
  decide (x.decimal.coefficient = 1 ∧ x.decimal.places = 0)

structure Rounded (x : Sample) : Prop where
  input : Round.Exact (Round.signed x.sign x.text) x.decimal
  digits : Sign.DigitsReady .plain x.decimal
  sign : x.decimal.negative = x.sign
  result : x.raw.digits * 10 ^ x.decimal.places = x.decimal.coefficient * 1000
  plural : x.singular = true ↔ x = .probe

theorem rounded (x : Sample) : Rounded x := by
  refine ⟨Round.parsed ?_,⟨.fraction (Round.fixedDone _ _ _ (Nat.succ_pos 0)),
    Round.Body.sound ?_,?_⟩,?_,?_,?_⟩
  · cases x <;> rfl
  · cases x <;> rfl
  · cases x <;> decide
  · cases x <;> rfl
  · cases x <;> rfl
  · cases x <;> decide

theorem small (x : Sample) (site : Site) : (x.numeral site).length ≤ 4 := by
  cases x <;> cases site <;> decide

end JsProof.Objects.Intl.Speed
