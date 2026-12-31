import ObjectIntlTemporalZoneControls

/-!
ECMA-402 partitioning for en-US defaults. For two distinct dates or
two partial dates there is no single shared date field in this pattern.
Two clock readings on a common date share the date and its literal
separator. All time fields remain endpoint-specific across noon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalZone
open Values (Text)
open DatePlain (Shape)
open Options (ascii)
open NumberSpan (Origin Item)

open TemporalWall (part two)
open TemporalEra (decimal)

def dates (s : Shape) (p : Dates.Parts) (o : Origin) : List Item :=
  let m := part o "month" (decimal (p.month.toNat+1))
  let d := part o "day" (decimal p.day.toNat)
  let y := part o "year" (decimal p.year.toNat)
  let slash := part o "literal" (ascii "/")
  match s with
  | .date | .dateTime => [m,slash,d,slash,y]
  | .monthDay => [m,slash,d]
  | .yearMonth => [m,slash,y]
  | .time => []

def hours (g : Gaps) (p : Dates.Parts) (o : Origin) : List Item :=
  short p o ++ [part o "literal" (ascii ":"), part o "second" (two p.second.toNat),
    part o "literal" g.period, part o "dayPeriod" (ascii (if p.hour < 12 then "AM" else "PM"))]

def single (g : Gaps) (s : Shape) (p : Dates.Parts) (o : Origin) :=
  match s with
  | .time => hours g p o
  | .dateTime => dates s p o ++ part o "literal" (ascii ", ") :: hours g p o
  | _ => dates s p o

def sameDate (l r : Dates.Parts) :=
  decide (l.year = r.year ∧ l.month = r.month ∧ l.day = r.day)

def pair (g : Gaps) (s : Shape) (l r : Dates.Parts) :=
  let sep := part .shared "literal" g.between
  if s = .dateTime && sameDate l r then
    dates s l .shared ++ part .shared "literal" (ascii ", ") ::
      (hours g l .start ++ sep :: hours g r .finish)
  else single g s l .start ++ sep :: single g s r .finish

structure Point where
  shape : Shape
  second : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def rows (g : Gaps) (range : Bool) (a : Point) : List Item :=
  if range then pair g a.shape (civil a.shape false) (civil a.shape true)
  else single g a.shape (civil a.shape a.second) .shared

def schedule (range : Bool) : List Point :=
  if range then [⟨.date,false⟩,⟨.dateTime,false⟩,⟨.monthDay,false⟩,⟨.time,false⟩,⟨.yearMonth,false⟩]
  else [⟨.date,false⟩,⟨.dateTime,false⟩,⟨.dateTime,true⟩,⟨.monthDay,false⟩,
    ⟨.time,false⟩,⟨.time,true⟩,⟨.yearMonth,false⟩]

theorem scheduled (r) : (schedule r).length = if r then 5 else 7 := by cases r <;> rfl

theorem projected (s) : sameDate (civil s false) (civil s true) = true ↔
    s = .dateTime ∨ s = .time := by cases s <;> decide +kernel

end JsProof.Objects.Intl.TemporalZone
