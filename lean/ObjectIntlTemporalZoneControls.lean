import ObjectIntlTemporalZoneCivil
import ObjectIntlTemporalWallPattern

/-!
The Script samples two separators from independent legacy Date inputs.
This en-US h12 UTC data family permits arbitrary separators. The time
predicate can throw on the final item if it is a literal. The date
predicate has a required match, followed by ordinary property access.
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

structure Gaps where
  period : Text
  between : Text
  deriving Repr, DecidableEq, Lean.ToExpr

def short (p : Dates.Parts) (o : Origin) : List Item :=
  [part o "hour" (TemporalEra.decimal ((p.hour.toNat+11)%12+1)),
   part o "literal" (ascii ":"), part o "minute" (two p.minute.toNat)]

def periodCondition : List Item → Option Text
  | [] => some []
  | x::xs => do
    if x.kind = ascii "literal" then
      let next ← xs.head?
      if next.kind = ascii "dayPeriod" then return x.value
    periodCondition xs

def dateCondition : List Item → Option Text
  | [] => none
  | x::xs =>
    if x.kind = ascii "literal" && x.origin = .shared then some x.value
    else dateCondition xs

def early : Dates.Parts := {year:=1970,month:=0}
def late : Dates.Parts := {early with minute:=1,second:=26,ms:=400}
def start : Dates.Parts := {early with day:=2}
def finish : Dates.Parts := {start with year:=1971}

theorem endpoints :
    DatePrimitive.millis early = 0 ∧ DatePrimitive.millis late = 86400 ∧
    DatePrimitive.millis start = 1*86400*1000 ∧
    DatePrimitive.millis finish = 366*86400*1000 := by decide +kernel

def shortTime (g : Gaps) (pair : Bool) : List Item :=
  let leading := if pair then short early .start ++
    part .shared "literal" g.between :: short late .finish
    else short early .shared
  leading ++ [part .shared "literal" g.period,part .shared "dayPeriod" (ascii "AM")]

def shortDate (g : Gaps) :=
  TemporalWall.calendar start .start ++
    part .shared "literal" g.between :: TemporalWall.calendar finish .finish

def observed (g : Gaps) (pair : Bool) : Option Gaps := do
  let space ← periodCondition (shortTime g pair)
  let sep ← if pair then dateCondition (shortDate g) else some []
  return ⟨space,sep⟩

theorem selected (g : Gaps) (pair : Bool) :
    observed g pair = some ⟨g.period,if pair then g.between else []⟩ := by
  cases pair <;> rfl

end JsProof.Objects.Intl.TemporalZone
