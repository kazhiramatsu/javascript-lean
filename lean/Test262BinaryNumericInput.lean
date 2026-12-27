import Test262NumericInvalid
import Test262BinaryCalls

/-!
In all three contexts primitive strings have no side effects. Identify
the interpreter's result with the conversion judgment for UTF-16 input.
The argument to Number is present, so an empty string still goes through
the StringNumericLiteral grammar.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.BinaryScript.NumericInput
open Values Objects
open GeneratorMeta (V)
abbrev input (s : Text) : V := .primitive (.text s)

theorem numeric (s : Text) :
    Test262.Compound.numeric (input s) =
      (NumericText.toNumber s).map (fun n => Objects.Completion.normal (number n)) := by
  change (do let n ← NumericText.toNumber s; return Objects.Completion.normal (number n)) = _
  cases NumericText.toNumber s <;> rfl

theorem converted_text (s : Text) (h : World) :
    converted .sub h (input s) =
      (NumericText.toNumber s).bind (fun n => done h (number n)) := by
  change lift ((Test262.Compound.numeric (input s)).map (fun result => (result,h))) = _
  rw [numeric]
  cases NumericText.toNumber s <;> rfl

theorem to_number (s : Text) (h : World) (allowBig : Bool) :
    toNumber h allowBig (input s) =
      (NumericText.toNumber s).bind (fun n => done h (number n)) := by
  rw [toNumber,converted_text]
  cases NumericText.toNumber s <;> rfl

theorem application (s : Text) (h : World) :
    invoke false .number (some (input s)) h =
      (NumericText.toNumber s).bind (fun n => done h (number n)) := by
  change forward (toNumber h true (input s)) (construct false) = _
  rw [to_number]
  cases NumericText.toNumber s <;> rfl

theorem applied_iff (s : Text) (h : World) (n : Number) :
    invoke false .number (some (input s)) h = done h (number n) ↔
      NumericText.Converts s n := by
  rw [application,← NumericText.toNumber_iff]
  cases read : NumericText.toNumber s with
  | none => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  | some x =>
    change done h (number x) = done h (number n) ↔ some x = some n
    constructor
    · intro ok
      cases ok; rfl
    · intro ok
      cases ok; rfl

theorem unary_eq (s : Text) (h : World) :
    unary .positive (input s) h = invoke false .number (some (input s)) h :=
  (to_number s h false).trans (application s h).symm

theorem nan_iff (s : Text) (h : World) :
    invoke false .number (some (input s)) h = done h (number .nan) ↔
      s.length ≤ 1024 ∧ NumericText.parse (NumericText.trim s) = none := by
  rw [applied_iff,← NumericText.toNumber_iff,NumericText.invalid_iff]

theorem forbidden (bad : NumericText.Invalid.Excluded u) {s : Text}
    (hit : u ∈ s) (budget : s.length ≤ 1024) (h : World) :
    invoke false .number (some (input s)) h = done h (number .nan) ∧
    unary .positive (input s) h = done h (number .nan) ∧
    invoke false .isNaN (some (input s)) h = done h (GeneratorMeta.flag true) := by
  have ok := NumericText.Invalid.number bad hit budget
  rw [unary_eq,application,ok]
  refine ⟨rfl,rfl,?_⟩
  change forward (toNumber h false (input s)) (fun n t =>
    done t (GeneratorMeta.flag (nanTest n))) = _
  rw [to_number,ok]
  rfl

end JsProof.Test262.BinaryScript.NumericInput
