import Test262BigIntWidthInputs

/-! The first argument goes through ToNumber and ToIndex.
The second argument goes through ToBigInt even at zero width. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.BigIntWidth
open Objects DataViews

def indexNumber (n : Values.Number) : Output Nat :=
  match toIndex n with
  | .ok b => .ok b
  | .error _ => .error .rangeError

theorem index_iff : indexNumber n = .ok b ↔
    ArraySearch.truncate n = .natural b ∧ b ≤ ArraySearch.limit := by
  rw [indexNumber,← toIndex_iff]
  cases toIndex n with
  | ok => exact ⟨fun h => by cases h; rfl,fun h => by cases h; rfl⟩
  | error => exact ⟨(fun h => by cases h),fun h => by cases h⟩

theorem outside_iff : indexNumber n = .error .rangeError ↔
    ∀ b, ArraySearch.truncate n = .natural b → ArraySearch.limit < b := by
  constructor
  · intro no b found
    apply Nat.lt_of_not_le
    intro bound
    rw [index_iff.mpr ⟨found,bound⟩] at no;cases no
  · intro outside
    cases h : toIndex n with
    | error => rw [indexNumber,h]
    | ok b =>
      obtain ⟨same,bound⟩ := toIndex_iff.mp h
      exact False.elim (Nat.not_lt.mpr bound (outside b same))

def asIndex : Output Objects.Value → Option (Output Nat)
  | .error e => some (.error e)
  | .ok (.symbol _) | .ok (.primitive (.big _)) => some (.error .typeError)
  | .ok (.primitive d) => do return indexNumber (← ArrayScripts.primitiveNumber d)
  | .ok (.object _) => none

def asInteger : Output Objects.Value → Option (Output Int)
  | .error e => some (.error e)
  | .ok v => do
    match ← BigIntConversion.toBigInt v with
    | .value z => return .ok z
    | .typeError => return .error .typeError
    | .syntaxError => return .error .syntaxError
    | _ => none

theorem asInteger_iff :
    asInteger (.ok v) = some (.ok z) ↔ BigIntConversion.Converted v (.value z) := by
  rw [asInteger,← BigIntConversion.conversion_iff]
  constructor
  · intro ok
    obtain ⟨r,run,last⟩ := Assign.bind_some_iff.mp ok
    cases r <;> cases last
    exact run
  · intro run;rw [run];rfl

theorem asInteger_string : asInteger (.ok (.primitive (.text s))) = some (.ok z) ↔
    BigIntText.Literal s z := by
  rw [asInteger_iff,← BigIntConversion.conversion_iff,BigIntConversion.string_value]

theorem asInteger_syntax : asInteger (.ok (.primitive (.text s))) = some (.error .syntaxError) ↔
    ∀ z, ¬BigIntText.Literal s z := by
  rw [asInteger,← BigIntConversion.string_error]
  constructor
  · intro ok
    obtain ⟨r,run,last⟩ := Assign.bind_some_iff.mp ok
    cases r <;> cases last
    exact run
  · intro run;rw [run];rfl

theorem asInteger_number (n : Values.Number) :
    asInteger (.ok (.primitive (.number n))) = some (.error .typeError) := rfl

end JsProof.Test262.BigIntWidth
