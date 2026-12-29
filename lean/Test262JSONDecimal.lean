import Test262Number
import Test262Decimal
import Test262NumericText
import ObjectAssignPlan

/-! Finite decimal operands with one optional numeric addition.
The signs include unary negation of zero. The input coefficients and
the sum are rounded separately, each by the binary64 nearest rule.
No expected serialization is available to either calculation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONDecimal
open Values (Number Text)
open Objects.Assign (bind_some_iff)

structure Literal where
  negative : Bool
  coefficient : Nat
  exponent : Int
  deriving Repr, Lean.ToExpr

def literal (negative : Bool) (digits : Text) : Option Literal := do
  let some (.decimal false c e) := NumericText.decimal digits | none
  return ⟨negative,c,e⟩

def convert (x : Literal) : Option Number :=
  Decimal.ofParts x.negative x.coefficient x.exponent

def Converts (x : Literal) (n : Number) :=
  let r := Decimal.parts x.coefficient x.exponent
  x.coefficient < 10^20 ∧ x.exponent.natAbs ≤ 4096 ∧
    Decimal.Rounded x.negative r.1 r.2 n

theorem convert_iff {x n} : convert x = some n ↔ Converts x n :=
  Decimal.ofParts_iff ..

def negativeSum (x y : Number) (v : Int) : Bool :=
  decide (v < 0) || (decide (x = .negZero) && decide (y = .negZero))

def add (x y : Number) : Option Number := do
  let a ← NumberOps.numerator (.number x)
  let b ← NumberOps.numerator (.number y)
  Decimal.ofRatio (negativeSum x y (a+b)) (a+b).natAbs NumberOps.scale

def Adds (x y z : Number) :=
  ∃ a b, NumberOps.numerator (.number x) = some a ∧ NumberOps.numerator (.number y) = some b ∧
    Decimal.Rounded (negativeSum x y (a+b)) (a+b).natAbs NumberOps.scale z

theorem add_iff {x y z} : add x y = some z ↔ Adds x y z := by
  unfold add
  constructor
  · intro ok
    obtain ⟨a,left,ok⟩ := bind_some_iff.mp ok
    obtain ⟨b,right,ok⟩ := bind_some_iff.mp ok
    exact ⟨a,b,left,right,(Decimal.ofRatio_iff ..).mp ok⟩
  · rintro ⟨a,b,left,right,rounded⟩
    exact bind_some_iff.mpr ⟨a,left,bind_some_iff.mpr ⟨b,right,(Decimal.ofRatio_iff ..).mpr rounded⟩⟩

inductive Expr where
  | atom (x : Literal)
  | sum (x y : Literal)
  deriving Repr, Lean.ToExpr

def compute : Expr → Option Number
  | .atom x => convert x
  | .sum x y => do add (← convert x) (← convert y)

inductive Computes : Expr → Number → Prop where
  | atom : Converts x n → Computes (.atom x) n
  | sum : Converts x a → Converts y b → Adds a b n → Computes (.sum x y) n

theorem compute_iff {e n} : compute e = some n ↔ Computes e n := by
  constructor
  · intro ok
    cases e with
    | atom => exact .atom (convert_iff.mp ok)
    | sum =>
      rw [compute] at ok
      obtain ⟨a,left,ok⟩ := bind_some_iff.mp ok
      obtain ⟨b,right,ok⟩ := bind_some_iff.mp ok
      exact .sum (convert_iff.mp left) (convert_iff.mp right) (add_iff.mp ok)
  · intro h
    cases h with
    | atom ok => exact convert_iff.mpr ok
    | sum l r s =>
      rw [compute]
      exact bind_some_iff.mpr ⟨_,convert_iff.mpr l,bind_some_iff.mpr ⟨_,convert_iff.mpr r,add_iff.mpr s⟩⟩

end JsProof.Test262.JSONDecimal
