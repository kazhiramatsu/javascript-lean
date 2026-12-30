import Test262IntlDatePlainSyntax
import ObjectIntlDateKindRange
import ObjectTemporalCalendarId

/-!
Build ISO records from the exact argument lists. PlainMonthDay and PlainYearMonth keep an independently checked Gregorian calendar id and their explicit reference year or day. Their internal ISO date supports the same projected construction, including leap-day validation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDatePlain
open Values (Text)
open Objects


open Intl.Options (ascii)
open Temporal (Payload)
open TemporalConstruct (Input Literal)
abbrev CalendarShape := Intl.DatePlain.Shape

def gregory := ascii "gregory"
def partialDate : CalendarShape → Bool
  | .monthDay | .yearMonth => true
  | _ => false

def localeOk (x : Text) : Bool :=
  decide (x = ascii "en-US") || decide (x = ascii "en-US-u-ca-gregory")

def initial : CalendarShape → List Literal → Option (List Literal)
  | .date,[.integer y,.integer m,.integer d] => some [.integer y,.integer m,.integer d]
  | .dateTime,[.integer y,.integer m,.integer d,.integer h,.integer n] =>
    some [.integer y,.integer m,.integer d,.integer h,.integer n]
  | .time,[.integer h,.integer n] => some [.integer h,.integer n]
  | .monthDay,[.integer a,.integer b,.text c,.integer d]
  | .yearMonth,[.integer a,.integer b,.text c,.integer d] =>
    if c = gregory then some [.integer a,.integer b,.missing,.integer d] else none
  | _,_ => none

def stamp : Payload → Option Int
  | .date d | .monthDay d | .yearMonth d => some (d.utc {hour := 12})
  | .time t => some ((Temporal.Date.mk 1970 1 1).utc t)
  | .dateTime d t => some (d.utc t)
  | _ => none

def checkOperand (s : CalendarShape) (args : List Literal) : Option Int := do
  guard (args.all Literal.safe)
  let iso ← initial s args
  let v ← (Input.mk s.family iso).evaluate
  let n ← stamp v
  guard (Temporal.validInstant n)
  return n

structure Operand (s : CalendarShape) (args : List Literal) (n : Int) : Prop where
  exacts : ∀ a, a ∈ args → a.Exact
  calendar : partialDate s = true → TemporalConstruct.atIndex args 2 = some (.text gregory)
  instant : Temporal.validInstant n = true
  record : ∃ iso v, initial s args = some iso ∧ (Input.mk s.family iso).Valid v ∧ stamp v = some n

theorem partial_name {s args iso} (done : initial s args = some iso)
    (yes : partialDate s = true) : TemporalConstruct.atIndex args 2 = some (.text gregory) := by
  unfold initial at done
  split at done <;> try cases yes
  all_goals try contradiction
  all_goals split at done <;> try contradiction
  all_goals rename_i h; rw [h]; rfl

theorem checked {s args n} (h : checkOperand s args = some n) : Operand s args n := by
  unfold checkOperand at h
  cases ready : args.all Literal.safe <;> rw [ready] at h
  · cases h
  change (initial s args).bind _ = _ at h
  obtain ⟨iso,first,tail⟩ := Assign.bind_some_iff.mp h
  obtain ⟨v,issued,matched⟩ := Assign.bind_some_iff.mp tail
  obtain ⟨n',value,last⟩ := Assign.bind_some_iff.mp matched
  cases bound : Temporal.validInstant n' <;> rw [bound] at last <;> cases last
  exact ⟨TemporalConstruct.exact_args ready,partial_name first,bound,iso,v,first,
    TemporalConstruct.valid issued,value⟩

end JsProof.Test262.IntlDatePlain
