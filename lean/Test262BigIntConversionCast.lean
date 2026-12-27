import Test262StringInteger
import Test262ByteConversionBig

/-! §7.1.13 ToBigInt rejects Number inputs, including exact integers.
§21.2.1.1 BigInt(value) converts an integral *Number value* exactly.
Only a string goes through the integer grammar of §7.1.14. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntConversion
open Values

inductive Result where
  | value (z : Int)
  | typeError
  | rangeError
  | syntaxError
  | testError
  deriving Repr, DecidableEq, Lean.ToExpr

def fromText (s : Text) : Result :=
  match BigIntText.parse s with
  | none => .syntaxError
  | some n => .value n

def toBigInt : Objects.Value → Option Result
  | .object _ => none
  | .symbol _ => some .typeError
  | .primitive (.big z) => some (.value z)
  | .primitive (.flag b) => some (.value (if b then 1 else 0))
  | .primitive (.text s) => some (fromText s)
  | .primitive _ => some .typeError

inductive Converted : Objects.Value → Result → Prop where
  | undef : Converted (.primitive .undef) .typeError
  | null : Converted (.primitive .null) .typeError
  | number : Converted (.primitive (.number n)) .typeError
  | symbol : Converted (.symbol sid) .typeError
  | bigint : Converted (.primitive (.big z)) (.value z)
  | bool : Converted (.primitive (.flag b)) (.value (if b then 1 else 0))
  | valid : BigIntText.Literal s z → Converted (.primitive (.text s)) (.value z)
  | invalid : (∀ z, ¬ BigIntText.Literal s z) → Converted (.primitive (.text s)) .syntaxError

theorem conversion_iff : toBigInt x = some r ↔ Converted x r := by
  constructor
  · intro ok
    cases x with
    | object => cases ok
    | symbol => cases ok; exact .symbol
    | primitive d =>
      cases d with
      | undef => cases ok; exact .undef
      | null => cases ok; exact .null
      | big => cases ok; exact .bigint
      | flag => cases ok; exact .bool
      | number => cases ok; exact .number
      | text s =>
        rw [toBigInt,fromText] at ok
        cases h : BigIntText.parse s with
        | none =>
          rw [h] at ok; cases ok; exact .invalid (BigIntText.syntax_iff.mp h)
        | some n =>
          rw [h] at ok; cases ok; exact .valid (BigIntText.parse_iff.mp h)
  · intro spec
    cases spec with
    | valid read => rw [toBigInt,fromText,BigIntText.parse_iff.mpr read]
    | invalid bad => rw [toBigInt,fromText,BigIntText.syntax_iff.mpr bad]
    | _ => rfl

theorem string_value :
    toBigInt (.primitive (.text s)) = some (.value z) ↔ BigIntText.Literal s z := by
  rw [conversion_iff]
  exact ⟨fun h => by cases h; assumption,.valid⟩

theorem string_error :
    toBigInt (.primitive (.text s)) = some .syntaxError ↔ ∀ z, ¬ BigIntText.Literal s z := by
  rw [conversion_iff]
  exact ⟨fun h => by cases h; assumption,.invalid⟩

def number (n : Number) : Result :=
  match ByteConversions.integer (.number n) with
  | none => .rangeError
  | some z => .value z

theorem exact_iff : number n = .value z ↔ NumberOps.Exact (.number n) z := by
  rw [number,← ByteConversions.integer_iff]
  cases ByteConversions.integer (.number n) with
  | none => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  | some => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩

theorem range_iff : number n = .rangeError ↔ NumberOps.isInteger (.number n) = false := by
  rw [number,← ByteConversions.absent_iff]
  cases ByteConversions.integer (.number n) with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some => exact ⟨(fun h => by cases h),fun h => by cases h⟩

def invoke : Objects.Value → Option Result
  | .primitive (.number n) => some (number n)
  | x => toBigInt x

inductive Called : Objects.Value → Result → Prop where
  | whole : NumberOps.Exact (.number n) z → Called (.primitive (.number n)) (.value z)
  | fraction : NumberOps.isInteger (.number n) = false → Called (.primitive (.number n)) .rangeError
  | other : (∀ n, x ≠ .primitive (.number n)) → Converted x r → Called x r

theorem called_iff : invoke x = some r ↔ Called x r := by
  constructor
  · intro ok
    unfold invoke at ok
    split at ok
    next n =>
      cases ok
      cases h : ByteConversions.integer (.number n) with
      | none =>
        rw [range_iff.mpr (ByteConversions.absent_iff.mp h)]
        exact .fraction (ByteConversions.absent_iff.mp h)
      | some z =>
        rw [exact_iff.mpr (ByteConversions.integer_iff.mp h)]
        exact .whole (ByteConversions.integer_iff.mp h)
    next other => exact .other other (conversion_iff.mp ok)
  · intro called
    cases called with
    | whole exactValue => rw [invoke,exact_iff.mpr exactValue]
    | fraction nonIntegral => rw [invoke,range_iff.mpr nonIntegral]
    | other exclude converted =>
      unfold invoke
      split
      next n => exact False.elim (exclude n rfl)
      next => exact conversion_iff.mpr converted

theorem called_unique (a : Called x r) (b : Called x q) : r = q :=
  Option.some.inj ((called_iff.mpr a).symm.trans (called_iff.mpr b))

theorem numeric_boundary (n : Number) :
    Converted (.primitive (.number n)) .typeError ∧ ¬ Called (.primitive (.number n)) .typeError := by
  refine ⟨.number,?_⟩
  rw [← called_iff,invoke,number]
  cases ByteConversions.integer (.number n) <;> intro h <;> cases h

end JsProof.Test262.BigIntConversion
