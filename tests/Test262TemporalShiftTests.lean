import ObjectTemporalCivilShift
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Shift.Control

def check (s : System) (k : CalendarYear.Kind) (p : Place) (d : Amount)
    (sub reject : Bool) : Option (Option Place) := do
  let v ← createDate s k {year:=some p.year,month:=some p.month,day:=some p.day}
  match ← perform s k v d sub reject with
  | .normal u => return some u.place
  | .rangeError => return none

def g := System.fixed .gregory

theorem clamp : check g .date ⟨2024,1,31⟩ {months:=1} false false =
    some (some ⟨2024,2,29⟩) := by kernel_rfl
theorem tooLong : check g .date ⟨2024,1,31⟩ {months:=1} false true =
    some none := by kernel_rfl
theorem combine : check g .dateTime ⟨2024,2,29⟩ {years:=1,months:=1} false true =
    some (some ⟨2025,3,29⟩) := by kernel_rfl
theorem nextDay : check g .zoned ⟨1999,12,31⟩ {days:=1} false true =
    some (some ⟨2000,1,1⟩) := by kernel_rfl
theorem negative : check g .zoned ⟨2024,1,30⟩ {months:= -1} true false =
    some (some ⟨2024,2,29⟩) := by kernel_rfl
theorem week : check g .date ⟨2025,1,3⟩ {weeks:=1,days:=2} true true =
    some (some ⟨2024,12,25⟩) := by kernel_rfl
theorem postClamp : check g .date ⟨2023,1,31⟩ {months:=1,days:=1} false false =
    some (some ⟨2023,3,1⟩) := by kernel_rfl
theorem monthsOnly : check g .yearMonth ⟨2024,11,1⟩ {months:=3} false true =
    some (some ⟨2025,2,1⟩) := by kernel_rfl
theorem adar : check .hebrew .date ⟨5784,6,14⟩ {years:=1} false false =
    some (some ⟨5785,6,14⟩) := by kernel_rfl
theorem missing : check .hebrew .date ⟨5784,6,14⟩ {years:=1} false true =
    some none := by kernel_rfl
theorem backward : check .chinese .date ⟨2023,3,10⟩ {years:=1} false false =
    some (some ⟨2024,2,10⟩) := by kernel_rfl
theorem across : check .hebrew .date ⟨5784,1,10⟩ {months:=13} false false =
    some (some ⟨5785,1,10⟩) := by kernel_rfl
theorem era : check g .date ⟨1,1,1⟩ {days:=1} true false =
    some (some ⟨0,12,31⟩) := by kernel_rfl
theorem prior_day : check .dangi .date ⟨1900,1,1⟩ {days:=1} true false =
    some (some ⟨1899,12,30⟩) := by kernel_rfl
theorem outside : check .dangi .date ⟨1899,1,1⟩ {days:=1} true false =
    none := by kernel_rfl
theorem mixed : check g .date ⟨2023,4,8⟩ {months:=1,days:= -1} false false =
    none := by kernel_rfl

end JsProof.Objects.Temporal.Civil.Shift.Control

#print axioms JsProof.Objects.Temporal.Civil.Shift.Amount.inverse
#print axioms JsProof.Objects.Temporal.Civil.Shift.Amount.directions
#print axioms JsProof.Objects.Temporal.Civil.Shift.Valid.read
#print axioms JsProof.Objects.Temporal.Civil.Shift.opening
#print axioms JsProof.Objects.Temporal.Civil.Shift.chosen
#print axioms JsProof.Objects.Temporal.Civil.Shift.Chosen.missing
#print axioms JsProof.Objects.Temporal.Civil.Shift.Chosen.reason
#print axioms JsProof.Objects.Temporal.Civil.Shift.Target.unaltered
#print axioms JsProof.Objects.Temporal.Civil.Shift.landed
#print axioms JsProof.Objects.Temporal.Civil.Shift.advanced
#print axioms JsProof.Objects.Temporal.Civil.Shift.applied
#print axioms JsProof.Objects.Temporal.Civil.Shift.Applied.kept
#print axioms JsProof.Objects.Temporal.Civil.Shift.Applied.clock
#print axioms JsProof.Objects.Temporal.Civil.Shift.Applied.rejects
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.clamp
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.tooLong
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.combine
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.nextDay
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.negative
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.week
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.postClamp
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.monthsOnly
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.adar
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.missing
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.backward
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.across
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.era
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.outside
#print axioms JsProof.Objects.Temporal.Civil.Shift.Control.mixed
