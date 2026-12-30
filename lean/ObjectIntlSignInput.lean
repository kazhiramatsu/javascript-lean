import ObjectIntlRoundRaw

/-!
ECMA-402 (2026) §16.5.16. Inputs in the single-part-per-integer window.
Negative zero takes the dedicated branch before Number::toString.
The source certificates connect the other finite spellings to binary64.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Sign
open Values (Number Text)
open Round (Decimal)

inductive Magnitude where
  | zero | tiny | hundredth | large
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Operand where
  | finite (minus : Bool) (amount : Magnitude)
  | infinity (minus : Bool)
  | nan
  deriving Repr, Lean.ToExpr, DecidableEq

def Magnitude.number : Magnitude → Number
  | .zero => .posZero
  | .tiny => .signed false ⟨0x3f1a36e2eb1c432d,by decide⟩
  | .hundredth => .signed false ⟨0x3f847ae147ae147b,by decide⟩
  | .large => .ofNat 987

def withSign (minus : Bool) (v : Number) := if minus then v.negate else v

def Operand.number : Operand → Number
  | .finite b n => withSign b n.number
  | .infinity b => withSign b .posInfinity
  | .nan => .nan

def Magnitude.decimal (b : Bool) : Magnitude → Decimal
  | .zero => ⟨b,0,0⟩
  | .tiny => ⟨b,1,4⟩
  | .hundredth => ⟨b,1,2⟩
  | .large => ⟨b,987,0⟩

def Magnitude.literal : Magnitude → Text
  | .zero => [48]
  | .tiny => [48,46,48,48,48,49]
  | .hundredth => [48,46,48,49]
  | .large => [57,56,55]

def Magnitude.source (b : Bool) (n : Magnitude) := Round.signed b n.literal

theorem represented (b : Bool) (n : Magnitude) :
    Round.Exact (n.source b) (n.decimal b) := by
  apply Round.parsed
  cases b <;> cases n <;> rfl

theorem negative_zero : (Operand.finite true .zero).number = .negZero := rfl

end JsProof.Objects.Intl.Sign
