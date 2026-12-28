import ObjectBoundProperties
import ObjectArraySearchWindow

/-! ECMA-262 (2025) §20.2.3.2 steps 4–10. In particular, a boxed
Number is not coerced. The second argument counts only the values
after thisArg. There is no ToLength cap or conversion to int32. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Objects.BoundMetadata
open Values (Number Text)

def subtract (captured : Nat) : ArraySearch.Offset → Number
  | .natural n => .ofNat (n - captured)
  | .posInfinity => .posInfinity
  | _ => .ofNat 0

def arity (captured : Nat) : Value → Number
  | .primitive (.number n) => subtract captured (ArraySearch.truncate n)
  | _ => .ofNat 0

def label : Value → Text
  | .primitive (.text name) => BoundProperties.label name
  | _ => BoundProperties.label []

theorem exact_length {n : Nat} (finite : n ≤ 2^53) (captured : Nat) :
    arity captured (.primitive (.number (.ofNat n))) = .ofNat (n - captured) := by
  rw [arity,ArraySearch.trunc_nat finite]
  rfl

theorem fraction {x : Number} {units : Nat} (finite : x.finiteUnits = some (false,units))
    (captured : Nat) : arity captured (.primitive (.number x)) =
      .ofNat (units / 2^1074 - captured) := by
  rw [arity,ArraySearch.trunc_finite finite]
  rfl

theorem negative {x : Number} {units : Nat} (finite : x.finiteUnits = some (true,units))
    (captured : Nat) : arity captured (.primitive (.number x)) = .ofNat 0 := by
  rw [arity,ArraySearch.trunc_finite finite]
  cases units / 2^1074 with
  | zero => exact congrArg Number.ofNat (Nat.zero_sub captured)
  | succ => rfl

theorem special (captured : Nat) :
    arity captured (.primitive (.number .nan)) = .ofNat 0 ∧
    arity captured (.primitive (.number .negInfinity)) = .ofNat 0 ∧
    arity captured (.primitive (.number .posInfinity)) = .posInfinity :=
  ⟨congrArg Number.ofNat (Nat.zero_sub captured),rfl,rfl⟩

theorem default_length {v : Value} (different : ∀ n, v ≠ .primitive (.number n))
    (captured : Nat) : arity captured v = .ofNat 0 := by
  cases v with
  | primitive datum =>
    cases datum with
    | number n => exact False.elim (different n rfl)
    | _ => rfl
  | _ => rfl

theorem default_name {v : Value} (different : ∀ s, v ≠ .primitive (.text s)) :
    label v = BoundProperties.ascii "bound " := by
  cases v with
  | primitive datum =>
    cases datum with
    | text s => exact False.elim (different s rfl)
    | _ => rfl
  | _ => rfl

theorem labeled (s : Text) :
    label (.primitive (.text s)) = BoundProperties.ascii "bound " ++ s := rfl

end JsProof.Objects.BoundMetadata
