import ObjectIntlLunarCompareTrace

/-!
A split calendar implementation can report day 30 instead of 29. The
UTC conversion and Temporal date are computed first. Replaying the observed
formatter labels then refutes the common-provider assumption. There is no
claim about the engine's internal table or the astronomical calendar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarCompare
open Temporal.Civil
open Values (Text Number)
open Options (ascii)
open NumberSpan (Item)

open TemporalWall (part)

def exampleYear : Year := expand (21948,1370,0)
def exampleDate : DateValue := ⟨⟨2030,1,29⟩,exampleYear⟩

def output (day : Text) : List Item :=
  [part .shared "month" (ascii "1"),part .shared "literal" [47],part .shared "day" day,
   part .shared "literal" [47],part .shared "relatedYear" (ascii "2030")]

def yielded (d : Nat) : Report := ⟨2030,.named "M01",some d⟩

theorem seed2031 : Annual .chinese 19 2030 exampleYear := by
  have hit : Metric.locate .chinese (seed 19).epochDays = some (2030,exampleYear) := by kernel_rfl
  obtain ⟨plan,left,right⟩ := Metric.located hit
  exact ⟨plan,left,right⟩

theorem built2030 : construct .chinese 2030 1 30 = some exampleDate := by kernel_rfl

theorem recovered : display true .chinese 2030 (utc exampleDate) = some (yielded 29) := by
  unfold display
  rw [(converted built2030).decoded]
  kernel_rfl

theorem distinct :
    extract true false (output (ascii "30")) = some (yielded 30) ∧
    extract true false (output (ascii "29")) = some (yielded 29) ∧
    ¬ CalendarData true .chinese 2030 (utc exampleDate) (output (ascii "30")) := by
  have bad : extract true false (output (ascii "30")) = some (yielded 30) := by kernel_rfl
  refine ⟨bad,by kernel_rfl,?_⟩
  rintro ⟨r,eq,ok⟩
  rw [recovered] at eq
  cases eq
  have seen := (observed ok).complete
  change extract true false _ = _ at seen
  rw [bad] at seen
  contradiction

def prefixCount (i : Nat) : Option (Nat × Nat) := do
  let (_,z) ← Metric.locate .chinese (seed i).epochDays
  return (z.widths.length,if z.leapAfter.isSome then 1 else 0)

def prior : Nat → Option (Nat × Nat)
  | 0 => some (0,0)
  | i+1 => do
    let (n,a) ← prior i
    let (m,b) ← prefixCount i
    return (n+m,a+b)

structure Split : Prop where
  earlier : prior 19 = some (235,7)
  start : Annual .chinese 19 2030 exampleYear
  clipped : construct .chinese 2030 1 30 = some exampleDate
  iso : exampleDate.place.date exampleYear = ⟨2030,3,3⟩
  stamp : utc exampleDate = 21976 * Dates.dayMs
  civil : display true .chinese 2030 (utc exampleDate) = some (yielded 29)
  other : extract true false (output (ascii "30")) = some (yielded 30)
  excluded : ¬ CalendarData true .chinese 2030 (utc exampleDate) (output (ascii "30"))

theorem split : Split := by
  exact ⟨by kernel_rfl,seed2031,built2030,by kernel_rfl,by kernel_rfl,recovered,
    distinct.1,distinct.2.2⟩

end JsProof.Objects.Intl.LunarCompare
