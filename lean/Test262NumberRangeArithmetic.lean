import Test262NumberSurface
import Test262ObjectBoxLex

/-! The nearest value above one and division on two finite inputs.
Compare and divide using binary64 ranks and units. Both operands in
a division have a common unit, so it cancels in the quotient. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRange
open Values (Number)
open NumberSurface (Constant)

def nextOne := Number.ofBits 0x3ff0000000000001

theorem gap : (Number.ofNat 1).lt nextOne = true ∧
    NumberOps.numerator (.number nextOne) =
      some ((NumberOps.scale : Int) + 2^1022) ∧
    NumberOps.numerator (.number Constant.epsilon.value) = some (2^1022) ∧
    NumberOps.numerator (.number (.ofNat 1)) = some NumberOps.scale := by decide +kernel

theorem least {x : Number} (higher : (Number.ofNat 1).lt x = true) :
    nextOne.le x = true := by
  obtain ⟨_,valid,gt⟩ := (Number.lt_iff _ _).mp higher
  exact (Number.le_iff _ _).mpr ⟨by decide,valid,Int.add_one_le_of_lt gt⟩

def divide (x y : Number) : Option Number := do
  let (s,n) ← x.finiteUnits
  let (t,d) ← y.finiteUnits
  Decimal.ofRatio (s != t) n d

def Quotient (x y z : Number) :=
  ∃ s n t d, x.finiteUnits = some (s,n) ∧ y.finiteUnits = some (t,d) ∧
    Decimal.Rounded (s != t) n d z

theorem divide_iff {x y z : Number} : divide x y = some z ↔ Quotient x y z := by
  constructor
  · intro ok
    obtain ⟨⟨s,n⟩,hx,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨t,d⟩,hy,ok⟩ := Objects.Assign.bind_some_iff.mp ok
    exact ⟨s,n,t,d,hx,hy,(Decimal.ofRatio_iff ..).mp ok⟩
  · rintro ⟨s,n,t,d,hx,hy,rounded⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨(s,n),hx,
      Objects.Assign.bind_some_iff.mpr ⟨(t,d),hy,(Decimal.ofRatio_iff ..).mpr rounded⟩⟩

theorem underflow : Quotient Constant.minimum.value (.ofNat 2) .posZero :=
  divide_iff.mp (by decide +kernel)

inductive Bound where
  | natural (n : Nat)
  | decimal (n places : Nat)
  | constant (k : Constant)
  deriving Repr, Lean.ToExpr

def Bound.read : Bound → Option Number
  | .natural n => some (.ofNat n)
  | .decimal n p => Decimal.ofRatio false n (10^p)
  | .constant k => some k.value

def Reads (k : Constant) :=
  IntrinsicOwn.Reads NumberSurface.world k.holder k.key (.primitive (.number k.value))

def Bound.Means : Bound → Number → Prop
  | .natural n,x => x = .ofNat n
  | .decimal n p,x => Decimal.Rounded false n (10^p) x
  | .constant k,x => Reads k ∧ x = k.value

theorem observed {b : Bound} {x : Number} : b.read = some x ↔ b.Means x := by
  cases b with
  | natural n => exact ⟨fun h => (Option.some.inj h).symm,fun h => congrArg some h.symm⟩
  | decimal n p => exact Decimal.ofRatio_iff ..
  | constant k =>
    exact ⟨fun h => ⟨NumberSurface.readable k,(Option.some.inj h).symm⟩,
      fun h => congrArg some h.2.symm⟩

end JsProof.Test262.NumberRange
