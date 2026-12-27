import Test262ByteConversionRules

/-! Number.isInteger and number-to-BigInt conversion share an exact
dyadic denominator. In the BigInt64 script the argument expression
BigInt(value) can throw before the setter is even entered. Successful
conversions must survive signed 64-bit storage without changing value. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ByteConversions
open Values Objects.DataViews

def integer (x : Datum) : Option Int := do
  let u ← NumberOps.numerator x
  guard (u % (NumberOps.scale : Int) = 0)
  return u / (NumberOps.scale : Int)

theorem integer_iff : integer x = some z ↔ NumberOps.Exact x z := by
  constructor
  · intro ok
    obtain ⟨u,observed,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    rw [guard] at rest
    split at rest
    next divisible =>
      cases rest
      rw [NumberOps.Exact,Int.ediv_mul_cancel_of_emod_eq_zero divisible]
      exact observed
    next => cases rest
  · intro ok
    rw [integer,ok]
    have divisible := Int.emod_eq_zero_of_dvd (show (NumberOps.scale : Int) ∣
      z * (NumberOps.scale : Int) from ⟨z,Int.mul_comm _ _⟩)
    dsimp only [Bind.bind,Option.bind]
    rw [guard,ite_eq_left divisible]
    rw [Int.mul_ediv_cancel z (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt NumberOps.scale_pos))] <;> rfl

theorem absent_iff : integer x = none ↔ NumberOps.isInteger x = false := by
  constructor
  · intro noneFound
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,exactValue⟩ := (NumberOps.isInteger_iff x).mp yes
    rw [integer_iff.mpr exactValue] at noneFound
    cases noneFound
  · intro no
    cases value : integer x with
    | none => rfl
    | some _ => rw [(integer_iff.mp value).integer] at no;cases no

def cast : Datum → Option (Except Error Int)
  | .undef => some (.error .typeError)
  | .number n => some (match integer (.number n) with
      | none => .error .rangeError
      | some z => .ok z)
  | _ => none

inductive BigCase : Datum → Prop where
  | undefined : BigCase .undef
  | fraction : NumberOps.isInteger (.number n) = false → BigCase (.number n)
  | whole : NumberOps.Exact (.number n) z →
      Encoded .bigInt64 (.primitive (.big z)) (.big z) → BigCase (.number n)

def big : Datum → Bool
  | .undef => true
  | .number n => match integer (.number n) with
    | none => true
    | some z => compare .bigInt64 (.primitive (.big z)) (.big z)
  | _ => false

theorem big_iff : big x = true ↔ BigCase x := by
  constructor
  · intro ok
    cases x with
    | undef => exact .undefined
    | number n =>
      rw [big] at ok
      cases eq : integer (.number n) with
      | none => exact .fraction (absent_iff.mp eq)
      | some z =>
        rw [eq] at ok
        exact .whole (integer_iff.mp eq) (compare_iff.mp ok)
    | _ => cases ok
  · intro ok
    cases ok with
    | undefined => rfl
    | fraction no => rw [big,absent_iff.mpr no]
    | whole exactValue encoded => rw [big,integer_iff.mpr exactValue];exact compare_iff.mpr encoded

theorem BigCase.branches (ok : BigCase x) :
    (x = .undef ∧ cast x = some (.error .typeError)) ∨
    (x ≠ .undef ∧ NumberOps.isInteger x = false ∧ cast x = some (.error .rangeError)) ∨
    (∃ z, NumberOps.Exact x z ∧ cast x = some (.ok z) ∧
      Encoded .bigInt64 (.primitive (.big z)) (.big z)) := by
  cases ok with
  | undefined => exact .inl ⟨rfl,rfl⟩
  | fraction no => exact .inr (.inl ⟨(fun h => by cases h),no,by
      rw [cast,absent_iff.mpr no]⟩)
  | whole exactValue encoded =>
    exact .inr (.inr ⟨_,exactValue,by rw [cast,integer_iff.mpr exactValue],encoded⟩)

theorem all_big {xs : Column} : xs.all big = true ↔ ∀ x ∈ xs, BigCase x := by
  induction xs with
  | nil =>
    exact ⟨(fun _ _ no => by cases no),fun _ => rfl⟩
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true,big_iff,ih]
    constructor
    · rintro ⟨first,rest⟩ _ member
      cases member with
      | head => exact first
      | tail _ later => exact rest _ later
    · intro ok
      exact ⟨ok _ (.head _),fun _ here => ok _ (.tail _ here)⟩

end JsProof.Test262.ByteConversions
