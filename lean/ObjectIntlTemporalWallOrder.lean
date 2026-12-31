import ObjectIntlTemporalWallClock

/-!
Use the same selected style pair for both formatters. PlainDateTime
retains all fields. PlainDate strips the clock and PlainTime strips
the calendar. Do not sort argument values or replace range endpoints.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalWall
open TemporalOverlap (allowed)
open DateConflict (Field)
open Options (ascii)
open Values (Text)

inductive Site where
  | day | hour | date | time
  deriving Repr, Lean.ToExpr, DecidableEq

def calls : List Site := [.day,.hour,.date,.time]
def inputs : List (Shape × City) :=
  [(.dateTime,.apia),(.dateTime,.la),(.date,.apia),(.date,.la),(.time,.apia),(.time,.la)]

def Site.kind : Site → Shape
  | .day | .hour => .dateTime
  | .date => .date
  | .time => .time

def Site.city : Site → City
  | .day | .date => .apia
  | .hour | .time => .la

def Site.endpoints (x : Site) (pair : Bool) :=
  if pair then [City.apia,City.la] else [x.city]

def base : List Field := [.year,.month,.day,.period,.hour,.minute]

def Shape.style (s : Shape) :=
  if base.all (allowed s.form).contains then base else (allowed s.form).filter base.contains

theorem adjusted : Shape.dateTime.style = base ∧ Shape.date.style = [.year,.month,.day] ∧
    Shape.time.style = [.period,.hour,.minute] := ⟨rfl,rfl,rfl⟩

def City.options (c : City) : Digits.Access.Entries :=
  [("dateStyle",DateConflict.txt (ascii "short")),("timeStyle",DateConflict.txt (ascii "short")),
    ("timeZone",DateConflict.txt (ascii c.zone))]

def Site.desired (s : Site) : Text :=
  let p := civil s.kind s.city
  let n := match s.city with
    | .apia => p.day.toNat
    | .la => ((p.hour.toNat+11)%12+1)
  (Nat.toDigits 10 n).map Char.toNat

def Site.seek (s : Site) :=
  s.desired ++ if s.city = .la then ascii ":00" else []

def Site.avoid (s : Site) :=
  match s.city with
  | .apia => ascii "31"
  | .la => ascii "3:00"

theorem measured (s : Site) : s.desired = (if s.city = .apia then ascii "30" else ascii "2") :=
  by cases s <;> kernel_rfl

theorem relevant (s : Site) :
    (s.kind.style.map Field.name).contains (if s.city = .apia then "day" else "hour") = true :=
  by cases s <;> kernel_rfl

theorem gap (s : Site) (pair : Bool) :
    s.city ∈ s.endpoints pair ∧ ∀ c, (s.kind,c) ∈ inputs := by
  constructor
  · cases pair <;> cases s <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail
  · intro c
    cases c <;> cases s <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

end JsProof.Objects.Intl.TemporalWall
