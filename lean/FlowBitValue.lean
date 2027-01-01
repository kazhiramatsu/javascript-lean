import FlowEagerRules
import FlowCoercionOperand

/-!
ECMA-262 §§6.1.6, 13.5, 13.9 and 13.12. BigInts have infinitely many
sign bits. Number shifts and bitwise operators use 32-bit words. An
unsupported shift count never produces a JavaScript exception.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Flow
variable {sys : Machine} {m : Module} {s t : World} {x : Val} {q : Reply}
  {op : Binary} {code : Objects.Compound.Binary} {u : Unary} {e : Expr}

theorem SourceConversion.Operator.eager (pair : SourceConversion.Operator op code) :
    Eager op := by cases pair <;> intro <;> rfl

theorem Runs.unary_iff :
    Runs sys (eval m (.unary u e)) s q t ↔
      Follows sys s (eval m e) (fun a h => Runs sys (SourceConversion.unaryOp m u a) h) q t := by
  rw [eval,evaluate,Runs.force_bind_iff]
  exact Runs.then_iff fun _ _ _ _ => Iff.rfl

theorem Runs.unary (arg : Runs sys (eval m e) s (.ok x) t)
    (value : primitiveUnary u x = some q) :
    Runs sys (eval m (.unary u e)) s q t := by
  refine Runs.unary_iff.mpr (.inr ⟨_,_,arg,?_⟩)
  change Runs sys (SourceConversion.unaryOp m u x) t q t
  rw [SourceConversion.unaryOp,value]
  exact .done

namespace Bitwise
open Test262.BinaryScript.Big (bit)
open Test262.BinaryScript
open Test262.Compound.BinaryArithmetic (signed unsigned bits bitwise bitwise_bits encode)
open Values (Number)
variable {a b : Int}

/-- No finite width is assumed for either input or for the observed index. -/
theorem big_digits (a b : Int) :
    (∃ z, primitiveBinary .band (big a) (big b) = some (.ok (big z)) ∧
      ∀ k, bit z k = (bit a k && bit b k)) ∧
    (∃ z, primitiveBinary .bxor (big a) (big b) = some (.ok (big z)) ∧
      ∀ k, bit z k = (bit a k ^^ bit b k)) ∧
    (∃ z, primitiveBinary .bor (big a) (big b) = some (.ok (big z)) ∧
      ∀ k, bit z k = (bit a k || bit b k)) :=
  ⟨⟨Big.band a b,rfl,Big.combine_bit _ _ _⟩,
   ⟨Big.bxor a b,rfl,Big.combine_bit _ _ _⟩,
   ⟨Big.bor a b,rfl,Big.combine_bit _ _ _⟩⟩

theorem complement (a : Int) :
    primitiveUnary .complement (big a) = some (.ok (big (Big.complement a))) ∧
    (∀ k, bit (Big.complement a) k = !bit a k) ∧
    Big.complement (Big.complement a) = a :=
  ⟨rfl,Big.complement_bit a,Big.involution a⟩

theorem inverse_shift (a b : Int) :
    primitiveBinary .shr (big a) (big b) = primitiveBinary .shl (big a) (big (-b)) := rfl

theorem shift (a : Int) (bound : b.natAbs ≤ 4096) :
    primitiveBinary .shl (big a) (big b) =
      some (.ok (big (if b < 0 then a / (2 : Int)^b.natAbs else a * (2 : Int)^b.natAbs))) := by
  change (Big.shift a b).map _ = _
  rw [Big.shift,ite_eq_left bound]
  split <;> rfl

theorem unsupported (a b : Int) :
    primitiveBinary .shl (big a) (big b) = none ↔ 4096 < b.natAbs := by
  constructor
  · intro absent
    apply Nat.lt_of_not_ge
    intro bound
    rw [shift a bound] at absent
    cases absent
  · intro large
    change (Big.shift a b).map _ = none
    rw [Big.shift,ite_eq_right (Nat.not_le_of_gt large)]
    rfl

theorem unsigned_error (a b : Int) :
    primitiveBinary .ushr (big a) (big b) = some (.error .typeError) := rfl

theorem word_complement (x : Number) :
    primitiveUnary .complement (number x) =
      some (.ok (number (.ofInt (-(signed (unsigned x)) - 1)))) := rfl

theorem word_shifts (x y : Number) :
    let n := unsigned y % 32
    n < 32 ∧
    primitiveBinary .shl (number x) (number y) =
      some (.ok (number (.ofInt (signed ((unsigned x <<< n) % 2^32))))) ∧
    primitiveBinary .shr (number x) (number y) =
      some (.ok (number (.ofInt (signed (unsigned x) / (2 : Int)^n)))) ∧
    primitiveBinary .ushr (number x) (number y) =
      some (.ok (number (.ofNat (unsigned x >>> n)))) :=
  ⟨Test262.Compound.BinaryArithmetic.shift_bound y,rfl,rfl,rfl⟩

def word (f : Bool → Bool → Bool) (x y : Number) :=
  number (.ofInt (signed (encode ((bits 32 (unsigned x)).zipWith f (bits 32 (unsigned y))))))

theorem word_digits (x y : Number) :
    primitiveBinary .band (number x) (number y) = some (.ok (word (· && ·) x y)) ∧
    primitiveBinary .bxor (number x) (number y) = some (.ok (word (· != ·) x y)) ∧
    primitiveBinary .bor (number x) (number y) = some (.ok (word (· || ·) x y)) := by
  unfold word
  rw [← bitwise_bits,← bitwise_bits,← bitwise_bits]
  exact ⟨rfl,rfl,rfl⟩

theorem mixed (pair : SourceConversion.Operator op code) (z : Int) (x : Number) :
    primitiveBinary op (big z) (number x) = some (.error .typeError) ∧
    primitiveBinary op (number x) (big z) = some (.error .typeError) := by
  cases pair <;> exact ⟨rfl,rfl⟩

end Bitwise
end JsProof.Flow
