import ObjectIntlCalendarChoiceProof

/-!
Nest fresh result records in evaluation order. Addresses in these
lists count from the most recent formatter or snapshot. The second
alias assertion reads fmt1 again, even after the construction of fmt2.
All explicit lists and the helper roster keep their source order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCalendarChoice
open Values (Text Number)
open Objects


open Intl.CalendarChoice
open Intl.Options (ascii)
structure Entry where
  q : Query
  result : Answer
  deriving Repr, Lean.ToExpr

inductive Program where
  | alias (first tag second bad : Text) (a b c : Text)
  | direct (values : List Text) (aliases : List (Text × Text))
  | unavailable (allowed : List Text)
  | options (items : List Entry)
  | fallback
  | ignored
  deriving Repr, Lean.ToExpr

def checkCalendar (v : Text) : Operation :=
  .compare (.same (.calendar 0) (.literal v) true)

def one (x y : Text) : List Operation :=
  [.make ⟨none,some x⟩,.snapshot 0,checkCalendar y]

def aliasPlan (first key second bad a b c : Text) : List Operation :=
  one first a ++ [.make ⟨some key,none⟩,.snapshot 1,checkCalendar b] ++
    one second c ++ [.throws bad]

def both (x : Text) (c : Test) : List Operation :=
  [.make ⟨none,some x⟩,.snapshot 0,.compare c,
   .make ⟨some x,none⟩,.snapshot 0,.compare c]

def optionPlan (t : Entry) : List Operation :=
  [.make t.q,.snapshot 0,
   .compare (.same (.locale 0) (.literal t.result.locale) true),checkCalendar t.result.calendar]

def fallbackPlan : List Operation :=
  [.make ⟨none,none⟩,.snapshot 0,
   .make ⟨none,some islamic⟩,.snapshot 0,
   .compare (.includes [tabular] (some (.calendar 1)) (.calendar 0)),
   .make ⟨some islamic,none⟩,.snapshot 0,
   .compare (.includes [tabular] (some (.calendar 2)) (.calendar 0))]

def rgsaPlan : List Operation :=
  [.make ⟨none,none⟩,.snapshot 0,
   .compare (.same (.calendar 0) (.literal rgsa) false),
   .make ⟨none,some rgsa⟩,.snapshot 0,
   .compare (.same (.calendar 0) (.calendar 1) true),
   .make ⟨some rgsa,none⟩,.snapshot 0,
   .compare (.same (.locale 0) (.locale 2) true),
   .compare (.same (.calendar 0) (.calendar 2) true),
   .make ⟨some hebrew,none⟩,.snapshot 0,
   .make ⟨some hebrew,some rgsa⟩,.snapshot 0,
   .compare (.same (.locale 0) (.locale 1) true),
   .compare (.same (.calendar 0) (.calendar 1) true)]

def Program.plan : Program → List Operation
  | .alias f k s x a b c => aliasPlan f k s x a b c
  | .direct values aliases =>
    values.flatMap (fun x => one x x) ++ aliases.flatMap (fun (x,y) => one x y)
  | .unavailable allowed =>
    future.flatMap (fun x => both x (.includes allowed none (.calendar 0)))
  | .options items => items.flatMap optionPlan
  | .fallback => fallbackPlan
  | .ignored => rgsaPlan

def Program.size : Program → Nat
  | .alias .. => 4
  | .direct .. => 18
  | .unavailable .. => 16
  | .options .. => 8
  | .fallback => 2
  | .ignored => 6

def Program.observed : Program → Verdict
  | .fallback => .first 0 ⟨islamic,[tabular,gregory],true⟩
  | .ignored => .first 1 ⟨rgsa,[gregory],true⟩
  | p => .passed p.size
end JsProof.Test262.IntlCalendarChoice
