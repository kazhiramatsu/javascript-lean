import Test262TemporalAliasConstruct
import ObjectTemporalStrings

/-!
Accept an explicit full ISO date and calendar annotation. For partial
dates the caller must additionally certify the date as the first day
of the calendar month or the latest month-day reference date. Named
UTC plus a zero numeric offset is distinct from a fixed offset zone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

structure Reading where
  goal : ISO.Goal
  fields : ISO.Fields
  tags : ISO.Tags
  raw : Text

def readString (f : Family) (src : Text) : Option Reading := do
  let g ← ISO.target f
  let .ok _ := ISO.inspectFor g src | none
  let fields ← ISO.full false (src.takeWhile (· != 91))
  let tags ← ISO.tags {} .date src
  let raw ← tags.calendar
  return ⟨g,fields,tags,raw⟩

structure Parsed (f : Family) (src : Text) (r : Reading) : Prop where
  goal : ISO.target f = some r.goal
  guardOK : ∃ a, ISO.inspectFor r.goal src = .ok a
  fields : ISO.full false (src.takeWhile (· != 91)) = some r.fields
  tags : ISO.tags {} .date src = some r.tags
  calendar : r.tags.calendar = some r.raw

theorem parsed {f : Family} {src : Text} {r : Reading} (ok : readString f src = some r) :
    Parsed f src r := by
  unfold readString at ok
  obtain ⟨g,goal,ok⟩ := unpack ok
  cases h : ISO.inspectFor g src with
  | error _ => rw [h] at ok; cases ok
  | ok a =>
    rw [h] at ok
    obtain ⟨v,fields,ok⟩ := unpack ok
    obtain ⟨b,tags,ok⟩ := unpack ok
    obtain ⟨id,cal,ok⟩ := unpack ok
    cases ok
    exact ⟨goal,⟨a,h⟩,fields,tags,cal⟩

def Reading.data (r : Reading) (f : Family) : Option Data := do
  let d ← r.fields.date
  if f = .zonedDateTime then
    guard (r.tags.zone = some ISO.utcId ∧ r.fields.offset = .numeric 0)
    let t ← r.fields.time
    return .zoned (d.utc t)
  guard (r.tags.zone = none ∧ r.fields.offset = .absent)
  match f,r.fields.time with
  | .date,none => return .date d
  | .dateTime,some t => return .dateTime d t
  | .yearMonth,none => return .yearMonth d
  | .monthDay,none => return .monthDay d
  | _,_ => none

def matching (f : Family) (src : Text) (x : Cell) :=
  match readString f src with
  | none => false
  | some r => decide (Alias.resolve r.raw = some x.calendar ∧ r.data f = some x.data)

structure Matches (f : Family) (src : Text) (x : Cell) : Prop where
  decode : ∃ r, Parsed f src r ∧ Alias.Resolved CalendarId.all r.raw x.calendar ∧
    r.data f = some x.data

theorem matchesText {f : Family} {src : Text} {x : Cell} (ok : matching f src x) :
    Matches f src x := by
  unfold matching at ok
  cases h : readString f src with
  | none => rw [h] at ok; cases ok
  | some r =>
    rw [h] at ok
    obtain ⟨a,b⟩ := of_decide_eq_true ok
    exact ⟨r,parsed h,Alias.resolved a,b⟩

end JsProof.Test262.TemporalAlias
