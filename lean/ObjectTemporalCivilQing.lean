import ObjectTemporalMonth
import ObjectTemporalCalendarData

/-!
The simplified lunisolar rule for the year before ICU4X's joint table.
See icu_calendar 2.2.0, src/cal/east_asian_traditional/simple.rs,
Copyright © 2020-2024 Unicode, Inc. See docs/icu-calendar-license.txt.

All instants are signed integer milliseconds relative to the Unix epoch.
A solar term and the new moon starting the next month on the same local
day trigger intercalation, independent of their order within the day.
Only the year adjacent to the table is used by the civil provider.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Objects.Temporal.Qing

def day : Int := 86400000
def meanYear := day * 146097 / 400
def month := day * 295305888531 / 10000000000
def term := meanYear / 12
def offset := day * 1397 / 180 / 24

def anchor (date : Date) (h m : Int) :=
  date.epochDays * day + (h * 60 + m) * 60000 + offset

def solstice := anchor ⟨1999,12,22⟩ 7 44
def newMoon := anchor ⟨2000,1,6⟩ 18 14

def last (d base period : Int) :=
  base + (((d+1)*day - 1 - base) / period) * period

theorem brackets (d base period : Int) (positive : period > 0) :
    last d base period < (d+1)*day ∧ (d+1)*day ≤ last d base period + period := by
  let z := (d+1)*day - 1 - base
  have lo := Int.ediv_mul_le z (Int.ne_of_gt positive)
  have hi : z < (z / period + 1) * period :=
    (Int.ediv_lt_iff_lt_mul positive).mp (Int.lt_succ _)
  rw [Int.add_mul,Int.one_mul] at hi
  have cancel : base + z = (d+1)*day - 1 := by
    dsimp [z]
    rw [← Int.add_sub_assoc, Int.add_comm, Int.add_sub_cancel]
  have below := Int.add_le_add_left lo base
  have above := Int.add_lt_add_left hi base
  rw [cancel] at below
  rw [cancel, ← Int.add_assoc] at above
  exact ⟨Int.lt_of_le_sub_one below,Int.le_of_sub_one_lt above⟩

structure Cursor where
  moon : Int
  solar : Int
  used : Bool
  deriving Repr

def beginYear (y : Int) : Cursor :=
  let s := last (beforeYear y - 1) solstice meanYear
  ⟨last (s/day) newMoon month,s,false⟩

def repeatTerm (c : Cursor) := !c.used && decide ((c.moon+month)/day ≤ c.solar/day)

def step (c : Cursor) : Cursor :=
  if repeatTerm c then ⟨c.moon+month,c.solar,true⟩
  else ⟨c.moon+month,c.solar+term,c.used⟩

def advance : Nat → Nat → Cursor → Option Cursor
  | 0,_,_ => none
  | n+1,left,c =>
    if repeatTerm c then advance n left (step c)
    else if left = 0 then some c
    else advance n (left-1) (step c)

structure Plan where
  widths : List Nat
  leap : Option Nat
  finish : Int
  deriving Repr

def measure : Nat → Nat → Cursor → Option Plan
  | 0,_,_ => none
  | n+1,i,c => do
    let more := repeatTerm c
    if i = 12 && !more then return ⟨[],none,c.moon / day⟩
    let next := step c
    let width := next.moon/day - c.moon/day
    guard (width = 29 ∨ width = 30)
    if more then guard (0 < i)
    let rest ← measure n (if more then i else i+1) next
    return ⟨width.toNat::rest.widths,if more then some i else rest.leap,rest.finish⟩

def compute (y : Int) : Option (Int × Plan) := do
  let c ← advance 4 2 (beginYear y)
  return (c.moon/day,← measure 14 0 c)

end JsProof.Objects.Temporal.Qing
