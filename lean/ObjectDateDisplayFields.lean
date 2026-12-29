import ObjectDateCalendar
import ObjectTemporalRenderFields
import ObjectAssignPlan

/-!
Date strings under a UTC system time zone. The English abbreviations
come from ECMA-262 Tables 60 and 61. The implementation-selected name
remains a parameter. An absent name emits no parenthesized suffix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.Dates.Display
open Values (Text)
open Temporal.Options (ascii)
open Temporal.Render (digits time)
open Temporal.Rounding (Civil utc)

inductive Style where
  | calendar
  | full
  | clock
  | universal
  deriving Repr, DecidableEq, Lean.ToExpr

def Style.method : Style → String
  | .calendar => "toDateString"
  | .full => "toString"
  | .clock => "toTimeString"
  | .universal => "toUTCString"

def weekday : Nat → Option Text
  | 0 => some (ascii "Sun")
  | 1 => some (ascii "Mon")
  | 2 => some (ascii "Tue")
  | 3 => some (ascii "Wed")
  | 4 => some (ascii "Thu")
  | 5 => some (ascii "Fri")
  | 6 => some (ascii "Sat")
  | _ => none

def month : Nat → Option Text
  | 1 => some (ascii "Jan")
  | 2 => some (ascii "Feb")
  | 3 => some (ascii "Mar")
  | 4 => some (ascii "Apr")
  | 5 => some (ascii "May")
  | 6 => some (ascii "Jun")
  | 7 => some (ascii "Jul")
  | 8 => some (ascii "Aug")
  | 9 => some (ascii "Sep")
  | 10 => some (ascii "Oct")
  | 11 => some (ascii "Nov")
  | 12 => some (ascii "Dec")
  | _ => none

def year (y : Int) : Text :=
  if y < 0 then 45 :: digits 4 y.natAbs else digits 4 y.natAbs

def zoneName : Option Text → Text
  | none => []
  | some tz => [32,40] ++ tz ++ [41]

def zone (tz : Option Text) := ascii "+0000" ++ zoneName tz

structure Fields where
  weekday : Text
  month : Text
  day : Text
  year : Text
  clock : Text

def Fields.localDate (s : Fields) :=
  s.weekday ++ [32] ++ s.month ++ [32] ++ s.day ++ [32] ++ s.year

def Fields.utcDate (s : Fields) :=
  s.weekday ++ [44,32] ++ s.day ++ [32] ++ s.month ++ [32] ++ s.year

def spell (f : Fields) (tz : Option Text) : Style → Text
  | .calendar => f.localDate
  | .full => f.localDate ++ [32] ++ f.clock ++ zone tz
  | .clock => f.clock ++ zone tz
  | .universal => f.utcDate ++ [32] ++ f.clock

theorem independent (f : Fields) (a b : Option Text) :
    spell f a .calendar = spell f b .calendar ∧
    spell f a .universal = spell f b .universal := ⟨rfl,rfl⟩

theorem full (f : Fields) (tz : Option Text) :
    ∃ rest, spell f tz .full = f.localDate ++ 32 :: rest := by
  rw [spell,List.append_assoc,List.append_assoc]
  exact ⟨_,rfl⟩

def fields (ms : Int) : Option Fields := do
  let c ← utc (ms * 1000000)
  let wd ← weekday ((ms / dayMs + 4) % 7).toNat
  let mo ← month c.date.month
  return ⟨wd,mo,digits 2 c.date.day,year c.date.year,time .second c.time ++ ascii " GMT"⟩

structure Extracted (ms : Int) (f : Fields) (c : Civil) : Prop where
  calendar : c.date.dateTime c.time = true
  epoch : c.epoch = ms * 1000000
  weekday : weekday ((ms / dayMs + 4) % 7).toNat = some f.weekday
  month : month c.date.month = some f.month
  day : f.day = digits 2 c.date.day
  year : f.year = year c.date.year
  clock : f.clock = time .second c.time ++ ascii " GMT"

theorem extracted {ms f} (ok : fields ms = some f) : ∃ c, Extracted ms f c := by
  unfold fields at ok
  obtain ⟨c,hit,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨wd,w,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨mo,m,ok⟩ := Assign.bind_some_iff.mp ok
  cases ok
  obtain ⟨calendar,epoch⟩ := Temporal.Rounding.utc_exact hit
  exact ⟨c,calendar,epoch,w,m,rfl,rfl,rfl⟩

end JsProof.Objects.Dates.Display
