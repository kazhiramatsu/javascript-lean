import Test262PropertyNaNStore
import Test262KeyedValidNaN
import Test262NumberText

/-! The two induction variables each range over the actual nine
outputs of nans.js. Check the numeric bounds, prefix increments
and single-digit diagnostic interpolation on that finite domain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000
namespace JsProof.Test262.PropertyNaN
open Values Objects KeyedValid.NanInputs

structure Program where
  path : Path
  negate : Bool
  deriving Repr, Lean.ToExpr

def iteration (i : Nat) : Bool :=
  let x := Number.ofNat i
  x.lt (.ofNat 9) &&
    decide (Compound.ArithmeticNumber.sum x (.ofNat 1) = some (.ofNat (i+1))) &&
    decide (NumberText.render x = some [48+i])

def through : Nat → Bool
  | 0 => !(Number.ofNat 9).lt (.ofNat 9)
  | n+1 => through n && iteration n

set_option maxHeartbeats 1500000 in
theorem nine : through 9 = true := by kernel_rfl

theorem at_index {i n : Nat} (ok : through n = true) (small : i < n) :
    iteration i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero i small)
  | succ n ih =>
    obtain ⟨earlier,last⟩ := Bool.and_eq_true_iff.mp ok
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with
    | inl same => rw [same]; exact last
    | inr less => exact ih earlier less

def item : List Number → Nat → Option Number
  | [],_ => none
  | n :: _,0 => some n
  | _ :: ns,i+1 => item ns i

theorem found {i n : Nat} (lt : i < n) :
    item (List.replicate n .nan) i = some .nan := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ lt)

def asserted (neg : Bool) (y : Number) :=
  let eq := Harness.strict (.number y) (.number y)
  if neg then !eq else eq

def check (p : Program) := asserted p.negate .nan

def Verified (p : Program) : Prop :=
  ∃ ns, inputs = some ns ∧ ns.length = 9 ∧
    (Number.ofNat ns.length).lt (.ofNat ns.length) = false ∧
    ∀ i j, i < ns.length → j < ns.length →
      iteration i = true ∧ iteration j = true ∧
      ∃ x y, item ns i = some x ∧ item ns j = some y ∧
        Different p.path x y ∧ asserted p.negate y = true

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨_,inputs_nan,rfl,?_,?_⟩
  · kernel_rfl
  intro i j outer inner
  exact ⟨at_index nine outer,at_index nine inner,_,_,found outer,found inner,
    ⟨writes _ _ _,reads _ _,rfl⟩,ok⟩

end JsProof.Test262.PropertyNaN
