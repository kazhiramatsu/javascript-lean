import ObjectTemporalCalendarId
import ObjectTemporalStrings

/-!
Necessary grammar for the non-duration goals. Parse either an extended
or a compact date. Mixing the two date separators is impossible.
Time and numeric offset each choose their own separator style. Short
year-month and month-day dates carry a separate calendar constraint.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RejectStrings
open Values (Number Text)
open ISO (Goal Fields Tags State Offset)
open ISO (year two timed)

def compact (xs : Text) : Option (Date × Text) := do
  let (y,t) ← year xs
  let (m,t) ← two t
  let (d,t) ← two t
  let v : Date := ⟨y,m,d⟩
  guard v.valid
  return (v,t)

def longDate (required : Bool) (src : Text) : Option Fields := do
  let (d,t) ← ISO.date src <|> compact src
  match t with
  | [] => if required then none else some {date := some d}
  | 84::rest | 116::rest | 32::rest => timed (some d) rest
  | _ => none

def skipDash : Text → Text
  | 45::xs => xs
  | xs => xs

def shortYear (src : Text) : Option Fields := do
  let (y,t) ← year src
  let (m,[]) ← two (skipDash t) | none
  let d : Date := ⟨y,m,1⟩
  guard d.valid
  return {date := some d}

def shortMonth (src : Text) : Option Fields := do
  let t := match src with | 45::45::xs => xs | _ => src
  let (m,t) ← two t
  let (d,[]) ← two (skipDash t) | none
  let v : Date := ⟨1972,m,d⟩
  guard v.valid
  return {date := some v}

/-- Allow even ambiguous time-only forms. A failed test therefore excludes
both ways of parsing the input. -/
def bareTime : Text → Option Fields
  | 84::xs | 116::xs => timed none xs
  | xs => timed none xs

structure Candidate where
  parts : Fields
  shortForm : Bool := false
  deriving Repr

def read (g : Goal) (src : Text) : Option Candidate := do
  let long := longDate (decide (g = .instant ∨ g = .time)) src
  if let some fields := long then return ⟨fields,false⟩
  match g with
  | .time => return ⟨← bareTime src,false⟩
  | .yearMonth => return ⟨← shortYear src,true⟩
  | .monthDay => return ⟨← shortMonth src,true⟩
  | _ => none

theorem short_year {s c} (hit : read .yearMonth s = some c) (short : c.shortForm = true) :
    shortYear s = some c.parts := by
  unfold read at hit
  dsimp only at hit
  split at hit
  · cases hit; cases short
  · cases h : shortYear s <;> rw [h] at hit <;> cases hit
    rfl

theorem consumed {g s c} (hit : read g s = some c)
    (only : g = .instant ∨ g = .dateTime ∨ g = .zonedDateTime) :
    longDate (decide (g = .instant ∨ g = .time)) s = some c.parts ∧ c.shortForm = false := by
  unfold read at hit
  dsimp only at hit
  split at hit
  · cases hit; exact ⟨by assumption,rfl⟩
  · rcases only with rfl|rfl|rfl <;> cases hit

end JsProof.Objects.Temporal.RejectStrings
