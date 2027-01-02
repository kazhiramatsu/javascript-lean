import FlowClassRegExpUnicodeErrorStep
import Test262RegExpUnicodeLoop

/-! Stop at the first matching case. Order the endpoint tests so
    that the upper endpoint is only compared after a successful lower test. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeLoop.GuardFlow
open Flow (Runs)
open Flow.Linear (machine effect sequence Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open Values (Text Number)
open Objects.ArraySort (lex)
open RegExpUnicodeError (Extends preserved next start)
variable {h t : World} {s : Text}

def choices (s : Text) : List Text → Code Bool
  | [] => .done false
  | x :: xs => (.done (decide (s = x)) : Code Bool).bind fun hit =>
    if hit then .done true else choices s xs

theorem choices_effect (s : Text) (xs : List Text) (h : World) :
    effect (choices s xs) h = some (first s xs,h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [choices,sequence,first]
    by_cases eq : s = x
    · rw [decide_eq_true eq,ite_eq_left eq]
      rfl
    rw [decide_eq_false eq,ite_eq_right eq]
    exact ih

theorem first_eq {xs b} (ok : Switched s xs b) : first s xs = b := by
  induction ok with
  | defaultOnly => rfl
  | hit => rw [first,ite_eq_left rfl]
  | miss no _ ih => rw [first,ite_eq_right no,ih]

def interval (s : Text) : List (Text × Text) → Code Bool
  | [] => .done false
  | (a,b) :: xs => (.done (lex a s) : Code Bool).bind fun low =>
    if low then (.done (lex s b) : Code Bool).bind fun high =>
      if high then .done true else interval s xs
    else interval s xs

theorem interval_effect (s : Text) (xs : List (Text × Text)) (h : World) :
    effect (interval s xs) h = some (ranges s xs,h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [interval,sequence,ranges]
    cases lex a s <;> cases lex s b
    · exact ih
    · exact ih
    · exact ih
    · rfl

theorem ranges_eq {xs b} (ok : InRange s xs b) : ranges s xs = b := by
  induction ok with
  | done => rfl
  | short low _ ih => rw [ranges,low]; exact ih
  | long low high _ ih => rw [ranges,low,high]; exact ih
  | both low high => rw [ranges,low,high]; rfl

end JsProof.Test262.RegExpUnicodeLoop.GuardFlow
