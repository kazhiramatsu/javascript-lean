import Test262IntlTemporalWeekdayRead
import ObjectIntlTemporalWeekdayProof
import Test262IntlTemporalLimitRun

/-!
All four modes use the same date endpoints. Only single-string
formatting performs a second construction with the short weekday and
a PlainDateTime one nanosecond above its lower limit. Distinguish
the specification trace from the first hypothetical instant rejection.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalWeekday
open Values (Text Number)
open Objects


open Intl.TemporalLimit (Calendar Shape)
open Intl.TemporalWeekday
open Intl.Options (ascii)
open IntlTemporalEra (Form)

open Intl.NumberSpan (Item)
open Intl.TemporalWall (render included)
open IntlTemporalLimit (Pair Made Lower)

def getters (short : Bool) : Intl.Digits.Access.Entries :=
  (options short).map fun (k,v) => (k,Intl.DateConflict.txt (ascii v))

def selectedFields (short : Bool) : Intl.DatePlain.Request :=
  ⟨if short then [.weekday,.year,.month,.day,.hour,.minute]
    else [.weekday,.year,.month,.day],none⟩

theorem selection (short : Bool) :
    Intl.DatePlain.get (if short then .dateTime else .date) false (selectedFields short) =
      some (selectedFields short) := by cases short <;> rfl

def SinglePart (p : Program) (h : Bool) (ps : List Item) :=
  Found ps wd (spelling false h) ∧
  Stops (equals (spelling false h)) p.long (position h) ∧
  Found ps dd (if h then p.highDay else p.lowDay)

def StringTest (p : Program) (h : Bool) (ps : List Item) :=
  (∃ i, Stops (succeeds (render ps)) p.long i) ∧
    ∀ k ∈ endpoints p.form.range h, included (render ps)
      (if k then p.highDay else p.lowDay) = .flag true

def Evaluated (p : Program) :=
  if p.form.parts then
    if p.form.range then ∀ ps, Layout true false false ps → IntervalRun ps
    else ∀ h ps, Layout false false h ps → SinglePart p h ps
  else ∀ h ps, Layout p.form.range false h ps → StringTest p h ps

theorem evaluation {p} (good : Claims p) : Evaluated p := by
  obtain ⟨long,_,low,high⟩ := good
  rw [Evaluated]
  split
  · split
    · exact fun _ => interval
    · intro h ps data
      have a := single data
      rw [SinglePart,long,high,low]
      refine ⟨a.1,index _ _,?_⟩
      cases h <;> exact a.2
  · intro h ps data
    have a := allStrings data
    rw [StringTest,long,high,low]
    refine ⟨a.first,?_⟩
    intro k hit
    cases k <;> exact a.eachDay _ hit

structure Short (p : Program) : Prop where
  visited : Intl.DateAccess.Visited (getters true)
  dateTime : ∀ proto w, ∃ i t, Made proto none .dateTime false w i t
  someHit : ∀ ps, Layout false true false ps → ∃ i, Stops (succeeds (render ps)) p.short i

structure Passed (p : Program) : Prop where
  supplied : Claims p
  properties : Intl.DateAccess.Visited (getters false)
  styles : ∀ b : Bool, Intl.DatePlain.get (if b then .dateTime else .date) false (selectedFields b) =
    some (selectedFields b)
  dates : Pair none .date
  weekdays : position false = 1 ∧ position true = 6
  display : ∀ pair short high, ∃ ps, Layout pair short high ps
  checked : Evaluated p
  also : useShort p.form = true → Short p
  first : Lower

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  have good : Claims p := ok
  refine ⟨good,Intl.DateAccess.visited _,selection,IntlTemporalLimit.combined none .date,
    ⟨civilWeek.1,civilWeek.2.1⟩,possible,evaluation good,?_,IntlTemporalLimit.lower⟩
  intro yes
  refine ⟨Intl.DateAccess.visited _,fun proto w => IntlTemporalLimit.make proto none .dateTime false w,?_⟩
  intro ps data
  rw [good.2.1,ite_eq_left yes]
  exact (allStrings data).first

end JsProof.Test262.IntlTemporalWeekday
