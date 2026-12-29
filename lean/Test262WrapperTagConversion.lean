import Test262WrapperTagSlots

/-! Loose comparison in a pristine realm. The only primitive right
operands are nonnegative integers and Booleans. Boolean-to-Number
conversion on this side precedes DefaultValue on the left. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperTag
open Objects
open Values (Number)
open BoxedBrand (State Method)
open WrapperInheritance (Wrapper initial)

def op : Objects.Value → Option Method
  | .object i =>
    if i == Method.booleanValue.id then some .booleanValue else
    if i == Method.numberValue.id then some .numberValue else none
  | _ => none

def conversion : Conversion.Operations State where
  get h i k := read h i k (.object i)
  callable _ fn := (op fn).isSome
  call h fn receiver args := do
    let m ← op fn
    return (BoxedBrand.invoke m h.extra.slots receiver args,h)

def OrdinaryZero (w : Wrapper) : Prop :=
  read initial w.proto (.symbol 1) (.object w.proto) = some (.normal .undef,initial) ∧
  Conversion.Exotic.Converts conversion 1 initial none (.object w.proto)
    (.normal (.primitive w.family.zero),initial)

theorem ordinary_zero (w : Wrapper) : OrdinaryZero w := by
  cases w <;> exact ⟨rfl,Conversion.Exotic.run_iff.mp rfl⟩

inductive Scalar where
  | numeric (value : Nat)
  | boolean (value : Bool)
  deriving Lean.ToExpr, Repr

def Scalar.numericValue : Scalar → Number
  | .numeric n => .ofNat n
  | .boolean b => .ofNat (if b then 1 else 0)

def Scalar.check (v : Scalar) := Number.posZero.strictEqual v.numericValue

inductive Equal (w : Wrapper) (rhs : Scalar) : Prop where
  | number : OrdinaryZero w → w.family.zero = .number n →
      n.strictEqual rhs.numericValue = true → Equal w rhs
  | boolean : OrdinaryZero w → w.family.zero = .flag b →
      (Scalar.boolean b).numericValue.strictEqual rhs.numericValue = true → Equal w rhs

theorem equality_iff {w : Wrapper} {rhs : Scalar} : rhs.check = true ↔ Equal w rhs := by
  constructor
  · intro ok
    cases w with
    | numeric => exact .number (ordinary_zero _) rfl ok
    | boolean => exact .boolean (ordinary_zero _) rfl ok
  · intro yes
    cases yes with
    | number _ zero eq =>
      cases w with
      | numeric => cases zero; exact eq
      | boolean => cases zero
    | boolean _ zero eq =>
      cases w with
      | boolean => cases zero; exact eq
      | numeric => cases zero

end JsProof.Test262.WrapperTag
