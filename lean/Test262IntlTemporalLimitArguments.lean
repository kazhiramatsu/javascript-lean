import ObjectIntlTemporalLimitDate
import Test262IntlTemporalEraValues

/-!
Validate the calendar slot independently of the ISO numeric constructor.
No replacement of a failed date with one admitted by a legacy Date.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLimit
open Values (Text Number)
open Objects


open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open TemporalConstruct (Input Literal)

def numbers (s : Shape) (high : Bool) : List Int :=
  let d := civil s high
  let t := clock s high
  let ym := [d.year,(d.month : Int)]
  match s with
  | .yearMonth => ym
  | .date => ym ++ [Int.ofNat d.day]
  | .dateTime => ym ++ [d.day,t.hour,t.minute,t.second,t.millisecond,t.microsecond,t.nanosecond].map Int.ofNat

def arguments (c : Option Calendar) (s high) :=
  (numbers s high).map Literal.integer ++ c.toList.map (Literal.text ∘ Calendar.id)

def input (c : Option Calendar) (s : Shape) (high : Bool) : Input :=
  ⟨s.family,(arguments c s high).map fun t => match t with
    | .text _ => .missing
    | v => v⟩

def atCalendar (c : Option Calendar) (s : Shape) (high : Bool) : Option Text := do
  let i ← IntlTemporalEra.calendarIndex (.plain s.shape)
  let x := TemporalConstruct.atIndex (arguments c s high) i
  match x with
  | some (.text name) => return name
  | none => return Calendar.iso.id
  | _ => none

def checked (c : Option Calendar) (s high) :=
  (arguments c s high).all Literal.safe &&
    decide (atCalendar c s high = some (c.getD .iso).id)

theorem ok (c s high) : checked c s high = true := by
  cases c with
  | none => cases s <;> cases high <;> kernel_rfl
  | some k => cases k <;> cases s <;> cases high <;> kernel_rfl

theorem converted (c s high) :
    (input c s high).evaluate = some (payload s high) := by
  cases c with
  | none => cases s <;> cases high <;> kernel_rfl
  | some k => cases k <;> cases s <;> cases high <;> kernel_rfl

structure Arguments (c : Option Calendar) (s : Shape) (high : Bool) : Prop where
  exactArgs : ∀ t ∈ arguments c s high, t.Exact
  supplied : atCalendar c s high = some (c.getD .iso).id
  recognized : Temporal.CalendarId.known (c.getD .iso).id = true
  agrees : compatible s (c.getD .iso) (c.getD .iso) = true
  validated : (input c s high).Valid (payload s high)
  separate : Unclipped s high

theorem ready (c s high) : Arguments c s high := by
  obtain ⟨safe,has⟩ := Bool.and_eq_true_iff.mp (ok c s high)
  refine ⟨TemporalConstruct.exact_args safe,of_decide_eq_true has,?_,accepted ..,
    TemporalConstruct.valid (converted ..),unclipped ..⟩
  cases a : c.getD .iso <;> kernel_rfl

end JsProof.Test262.IntlTemporalLimit
