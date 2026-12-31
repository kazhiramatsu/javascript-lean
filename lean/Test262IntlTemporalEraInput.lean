import ObjectIntlTemporalEraFields
import Test262TemporalConstruct
import ObjectTemporalCalendarId
import Test262Reflexivity

/-!
Restricted argument schedules. Retain the Gregorian calendar as a
separate slot next to the ISO payload. The numeric constructor's date
components represent the ISO reference date even with a Gregorian
calendar. The two partial-date families need the calendar to match
the formatter. No calendar conversion or balancing is inferred.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalEra
open Values (Text Number)
open Objects


open Intl.TemporalEra
open Intl.Options (ascii)
open Temporal (World Family Payload)
open TemporalConstruct (Literal Input)

abbrev Subject := Intl.TemporalEra.Kind

structure Form where
  range : Bool
  parts : Bool
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.utc (m : Form) := m.range && !m.parts

def Form.method (m : Form) :=
  (if m.range then "formatRange" else "format") ++ if m.parts then "ToParts" else ""

def gregory := ascii "gregory"
def iso := ascii "iso8601"
def marked (m : Form) (k : Subject) : Bool :=
  match k with
  | .plain .yearMonth | .plain .monthDay => true
  | .plain .dateTime => m.range
  | .plain .date => m.parts && m.range
  | _ => false

def args (m : Form) (k : Subject) (right : Bool) : List Literal :=
  let suffix := if marked m k then [Literal.text gregory] else []
  match k with
  | .plain .date => [.integer 2025,.integer 11,.integer (if right then 5 else 4)] ++ suffix
  | .plain .yearMonth => [.integer 2025,.integer (if right then 12 else 11)] ++ suffix
  | .plain .monthDay => [.integer 11,.integer (if right then 14 else 4)] ++ suffix
  | .plain .time => [.integer (if right then 17 else 14),.integer 46]
  | .plain .dateTime =>
    if m.range then
      [.integer 2025,.integer 11,.integer (if right then 15 else 4),.integer 14,
        .integer (if right then 47 else 16),.integer 0,.integer 0,.integer 0,.integer 0] ++ suffix
    else [.integer 2025,.integer 11,.integer 4,.integer 14,.integer 46]
  | .instant => [.big (if right then 1000000000 else 0)]

def calendarIndex : Subject → Option Nat
  | .plain .date => some 3
  | .plain .dateTime => some 9
  | .plain .yearMonth | .plain .monthDay => some 2
  | _ => none

def initial (m : Form) (k : Subject) (right : Bool) : Input :=
  ⟨k.family,(args m k right).map fun t => match t with
    | .text _ => .missing
    | v => v⟩

def calendar (m : Form) (k : Subject) :=
  (calendarIndex k).map fun _ => if marked m k then gregory else iso

def wellFormed (m : Form) (k : Subject) (right : Bool) :=
  let parameters := args m k right
  parameters.all Literal.safe &&
    match calendarIndex k with
    | none => true
    | some i =>
      match TemporalConstruct.atIndex parameters i with
      | some (.text name) => marked m k && decide (name = gregory)
      | none => !marked m k
      | _ => false

def sample (m : Form) (k : Subject) (right : Bool) : Payload :=
  match k with
  | .plain .date => .date ⟨2025,11,if right then 5 else 4⟩
  | .plain .yearMonth => .yearMonth ⟨2025,if right then 12 else 11,1⟩
  | .plain .monthDay => .monthDay ⟨1972,11,if right then 14 else 4⟩
  | .plain .time => .time {hour := if right then 17 else 14,minute:=46}
  | .plain .dateTime =>
    if m.range then .dateTime ⟨2025,11,if right then 15 else 4⟩
      {hour:=14,minute:=if right then 47 else 16}
    else .dateTime ⟨2025,11,4⟩ {hour:=14,minute:=46}
  | .instant => .instant (if right then 1000000000 else 0)

theorem explicit (m k right) : wellFormed m k right = true := by
  rcases m with ⟨r,p⟩
  cases k with
  | instant => cases right <;> rfl
  | plain s => cases s <;> cases r <;> cases p <;> cases right <;> kernel_rfl

theorem exactArgs (m k right) : ∀ x ∈ args m k right, x.Exact :=
  TemporalConstruct.exact_args (Bool.and_eq_true_iff.mp (explicit m k right)).1

theorem matchRequired (m : Form) : calendar m (.plain .yearMonth) = some gregory ∧
    calendar m (.plain .monthDay) = some gregory ∧ Temporal.CalendarId.known gregory = true :=
  ⟨rfl,rfl,by kernel_rfl⟩

end JsProof.Test262.IntlTemporalEra
