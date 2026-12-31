import ObjectIntlLunarCycleYear

/-!
Recover day, ordinal month, and leap-month code from the shared
civil provider. In the Hebrew leap year, Adar II is ordinal seven
with code M06. The actual date in March matters more than a comment
suggesting Adar I.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarMonth
open Values (Text)
open Options (ascii field)
open NumberSpan (Item refs textValue render)
open TemporalWall (part heap)

open Temporal.Civil (Code)
open Temporal.Civil.Metric (Lunar locate)
open DatePrimitive (millis)
open TemporalEra (decimal)

structure Stamp where
  year : Nat
  month : Nat
  day : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def Stamp.date (s : Stamp) : Dates.Parts :=
  {year:=.ofNat s.year,month:=.ofNat s.month,day:=.ofNat s.day}

structure Row where
  kind : Lunar
  stamp : Stamp
  expected : Text
  deriving Repr, Lean.ToExpr

def Row.instant (r : Row) := millis r.stamp.date

structure Reading where
  year : Nat
  ordinal : Nat
  code : Code
  day : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def read (c : Lunar) (ms : Int) : Option Reading := do
  let day := ms / Dates.dayMs
  let (y,z) ← locate c day
  let (month,date) ← z.atDay day
  guard (y > 0 ∧ y < 10000)
  return ⟨y.toNat, month,z.code month,date⟩

def hebrew (x : Reading) : Option (List Item) := do
  guard (x.code = ⟨6,false⟩)
  let word ← match x.ordinal with
    | 7 => some "Adar II"
    | 6 => some "Adar"
    | _ => none
  return [part .shared "day" (decimal x.day),part .shared "literal" [32],
    part .shared "month" (ascii word),part .shared "literal" [32],
    part .shared "year" (decimal x.year)]

def fourth (x : Reading) : Option (List Item) := do
  guard (x.code.number = 4)
  let spoken ← match x.year with
    | 2019 => some "ji-hai"
    | 2020 => some "geng-zi"
    | _ => none
  let word := if x.code.leap then "Fourth Monthbis" else "Fourth Month"
  return [part .shared "month" (ascii word),part .shared "literal" [32],
    part .shared "day" (decimal x.day),part .shared "literal" [44,32],
    part .shared "relatedYear" (decimal x.year),part .shared "literal" [40],
    part .shared "yearName" (ascii spoken),part .shared "literal" [41]]

def partition (c : Lunar) (x : Reading) :=
  match c with
  | .chinese | .dangi => fourth x
  | .hebrew => hebrew x
  | _ => none

def Row.output (r : Row) :=
  (read r.kind r.instant).bind (partition r.kind)

def column (c : Lunar) :=
  if c = .hebrew then ascii "year" else ascii "relatedYear"

def chinese (b : Bool) : Stamp := if b then ⟨2020,4,23⟩ else ⟨2019,4,15⟩
def march (b : Bool) : Stamp := if b then ⟨2024,2,15⟩ else ⟨2023,2,15⟩

theorem eastAsian {c} (calendar : c = Lunar.chinese ∨ c = Lunar.dangi) :
    read c (millis (chinese true).date) = some ⟨2020,5,⟨4,true⟩,1⟩ ∧
    read c (millis (chinese false).date) = some ⟨2019,4,⟨4,false⟩,11⟩ := by
  rcases calendar with rfl|rfl <;> exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem adar :
    read .hebrew (millis (march true).date) = some ⟨5784,7,⟨6,false⟩,5⟩ ∧
    read .hebrew (millis (march false).date) = some ⟨5783,6,⟨6,false⟩,22⟩ :=
  ⟨by kernel_rfl,by kernel_rfl⟩

end JsProof.Objects.Intl.LunarMonth
