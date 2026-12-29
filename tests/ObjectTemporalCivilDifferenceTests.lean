import ObjectTemporalCivilDifference
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 4500000
set_option maxRecDepth 36000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Temporal.Civil.Difference.Control
open Shift (Amount)
open Options (Measure)

def greg : System := .fixed .gregory

def date (s : System) (y : Int) (m d : Nat) : Option DateValue :=
  createDate s .date {year:=some y,month:=some m,day:=some d}

def gap (y z : Int) (m d n e : Nat) (u : Measure) (since := false) (s := greg) : Option Amount := do
  let a ← date s y m d
  let b ← date s z n e
  compute s .date since a b u

theorem forward : gap 2024 2024 1 31 3 30 .month =
    some {months:=1,days:=30} := by kernel_rfl
theorem mirrored : gap 2024 2024 3 30 1 31 .month true =
    some {months:=1,days:=29} := by kernel_rfl
theorem negated : gap 2024 2024 1 31 3 30 .month true =
    some {months:= -1,days:= -30} := by kernel_rfl
theorem extraDay : gap 2023 2024 2 28 2 29 .year =
    some {years:=1,days:=1} := by kernel_rfl
theorem backFebruary : gap 2025 2024 2 28 2 29 .year =
    some {months:= -11,days:= -28} := by kernel_rfl
theorem constrainAfterSearch : gap 2024 2025 2 29 2 28 .year =
    some {months:=11,days:=30} := by kernel_rfl
theorem hebrew : gap 5784 5785 6 1 6 1 .year false .hebrew =
    some {years:=1} := by kernel_rfl
theorem chinaElapsed : gap 2023 2024 3 1 2 1 .year false .chinese =
    some {months:=12} := by kernel_rfl
theorem chinaLeap : gap 2023 2024 3 1 3 1 .year false .chinese =
    some {years:=1,months:=1} := by kernel_rfl
theorem chinaReverse : gap 2024 2023 2 1 3 1 .year false .chinese =
    some {months:= -12} := by kernel_rfl
theorem weekRemainder : gap 2024 2024 4 7 3 1 .week =
    some {weeks:= -5,days:= -2} := by kernel_rfl
theorem identical : gap 2024 2024 1 15 1 15 .year =
    some {} := by kernel_rfl
theorem days : gap 2024 2024 1 15 1 21 .day =
    some {days:=6} := by kernel_rfl
theorem wrongUnit : gap 2024 2025 1 1 2 2 .hour =
    none := by kernel_rfl
theorem yearFuel : gap 1850 1978 1 3 1 3 .year =
    none := by kernel_rfl
theorem sixteenYears : gap 2000 2016 4 3 4 3 .month =
    some {months:=192} := by kernel_rfl
theorem sixtyThreeYears : gap 1926 1989 1 8 1 8 .month =
    some {months:=756} := by kernel_rfl
theorem reverseLong : gap 1989 1926 1 8 1 8 .month =
    some {months:= -756} := by kernel_rfl

def bounded (n : Nat) : Option Int := do
  let a ← date greg 1999 12 31
  let b ← date greg 2000 1 31
  let x ← seed greg a 0
  scan greg a b n 0 x

theorem monthFuel : bounded 1 = none := by kernel_rfl
theorem firstExcluded : bounded 2 = some 1 := by kernel_rfl
theorem missingMonth : gap 9 11 1 1 1 1 .month false .chinese =
    none := by kernel_rfl
theorem unknownYear : gap 9 11 1 1 1 1 .year false .chinese =
    none := by kernel_rfl

end JsProof.Objects.Temporal.Civil.Difference.Control

#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.forward
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.mirrored
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.negated
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.extraDay
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.backFebruary
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.constrainAfterSearch
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.hebrew
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.chinaElapsed
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.chinaLeap
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.chinaReverse
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.weekRemainder
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.identical
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.days
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.wrongUnit
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.yearFuel
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.sixteenYears
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.sixtyThreeYears
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.reverseLong
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.monthFuel
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.firstExcluded
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.missingMonth
#print axioms JsProof.Objects.Temporal.Civil.Difference.earlier
#print axioms JsProof.Objects.Temporal.Civil.Difference.later
#print axioms JsProof.Objects.Temporal.Civil.Difference.Future.advance
#print axioms JsProof.Objects.Temporal.Civil.Difference.crossed
#print axioms JsProof.Objects.Temporal.Civil.Difference.initial
#print axioms JsProof.Objects.Temporal.Civil.Difference.progress
#print axioms JsProof.Objects.Temporal.Civil.Difference.scanned
#print axioms JsProof.Objects.Temporal.Civil.Difference.Control.unknownYear
#print axioms JsProof.Objects.Temporal.Civil.Difference.compared
#print axioms JsProof.Objects.Temporal.Civil.Difference.searched
#print axioms JsProof.Objects.Temporal.Civil.Difference.yearSteps
#print axioms JsProof.Objects.Temporal.Civil.Difference.monthSteps
#print axioms JsProof.Objects.Temporal.Civil.Difference.Last.unique
#print axioms JsProof.Objects.Temporal.Civil.Difference.byDivision
#print axioms JsProof.Objects.Temporal.Civil.Difference.splitDays
#print axioms JsProof.Objects.Temporal.Civil.Difference.elapsed
#print axioms JsProof.Objects.Temporal.Civil.Difference.magnitude
#print axioms JsProof.Objects.Temporal.Civil.Difference.tail
#print axioms JsProof.Objects.Temporal.Civil.Difference.balanced
#print axioms JsProof.Objects.Temporal.Civil.Difference.calculated
#print axioms JsProof.Objects.Temporal.Civil.Difference.samePlace
#print axioms JsProof.Objects.Temporal.Civil.Difference.computed
#print axioms JsProof.Objects.Temporal.Civil.Difference.Result.recovers
