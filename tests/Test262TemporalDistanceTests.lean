import Test262TemporalDistance
import Test262ReplayFragments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6500000
set_option maxRecDepth 34000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance.Control
open Objects.Temporal Objects.Temporal.Civil GeneratorMeta
open TemporalMove (Context)

def base : Context := ⟨⟨.fixed .gregory,.date⟩,false⟩
def jan : TemporalBoundary.Start := ⟨{year:=some 2024,month:=some 1,day:=some 31},false⟩
def mar : TemporalBoundary.Start := ⟨{year:=some 2024,month:=some 3,day:=some 30},false⟩
def beginDate : List Action :=
  [.plain .calendar,.plain (.date (key "small") jan),.plain (.date (key "big") mar)]
def delta : Call :=
  ⟨.named (key "small"),.named (key "big"),ascii "months",{months:=1,days:=30}⟩
def accepted (c : Call) (since := false) :=
  verify {base with sub := since} (beginDate ++ [.assertion c])

theorem afterClamp : accepted delta := by kernel_rfl
theorem past : accepted
    {delta with first:=delta.second, second:=delta.first, expected := {months:=1,days:=29}} true := by kernel_rfl
theorem inlinePair : verify base [.plain .calendar,.assertion
    {delta with first:=.inlineValue jan, second:=.inlineValue mar}] := by kernel_rfl
theorem sameReceiver : accepted {delta with second := delta.first, expected := {}} := by kernel_rfl
theorem wrongDirection : accepted delta true = false := by kernel_rfl
theorem wrongCount : accepted {delta with expected := {months:=1,days:=29}} = false := by kernel_rfl
theorem wrongUnit : accepted {delta with largest := ascii "days"} = false := by kernel_rfl
theorem invalidUnit : accepted {delta with largest := ascii "moons"} = false := by kernel_rfl
theorem unsupportedClock : accepted {delta with largest := ascii "hours"} = false := by kernel_rfl
theorem noTest : verify base beginDate = false := by kernel_rfl
theorem shadow : verify base (beginDate ++ beginDate ++ [.assertion delta]) = false := by kernel_rfl
theorem temporalDeadZone : verify base (.assertion delta :: beginDate) = false := by kernel_rfl
theorem noCalendar : verify base (beginDate.tail ++ [.assertion delta]) = false := by kernel_rfl
theorem wrongType : accepted {delta with second := .named (key "calendar")} = false := by kernel_rfl

def input := "TemporalHelpers.assertDuration(   small.until(big, { largestUnit: \"months\" }),   0, 1, 0, 30, 0, 0, 0, 0, 0, 0, \"check 0\")"
theorem withASI : (read base input).isSome := by kernel_rfl
theorem explicit : (read base (input ++ ";")).isSome := by kernel_rfl
theorem swappedMethod : (read {base with sub := true} input).isNone := by kernel_rfl
theorem extraSource : (read base (input ++ "; side();")).isNone := by kernel_rfl
theorem negativeZero : (read base
    "TemporalHelpers.assertDuration(   small.until(big, { largestUnit: \"months\" }),   -0, 1, 0, 30, 0, 0, 0, 0, 0, 0, \"check 0\")").isNone := by kernel_rfl
theorem nonzeroClock : (read base
    "TemporalHelpers.assertDuration(   small.until(big, { largestUnit: \"months\" }),   0, 1, 0, 30, 2, 0, 0, 0, 0, 0, \"check 0\")").isNone := by kernel_rfl
theorem effectInMessage : (read base
    "TemporalHelpers.assertDuration(   small.until(big, { largestUnit: \"months\" }),   0, 1, 0, 30, 0, 0, 0, 0, 0, 0, f())").isNone := by kernel_rfl
theorem wrongMember : (read base
    "TemporalHelpers.assertDuration(   small.until(big, { smallestUnit: \"months\" }),   0, 1, 0, 30, 0, 0, 0, 0, 0, 0, \"check 0\")").isNone := by kernel_rfl
theorem badExpected : (read base
    "TemporalHelpers.assertDuration(   small.until(big, { largestUnit: \"months\" }),   0, 1, 0, 30 + 1, 0, 0, 0, 0, 0, 0, \"check 0\")").isNone := by kernel_rfl

end JsProof.Test262.TemporalDistance.Control

#print axioms JsProof.Test262.TemporalDistance.Control.afterClamp
#print axioms JsProof.Test262.TemporalDistance.Control.past
#print axioms JsProof.Test262.TemporalDistance.Control.inlinePair
#print axioms JsProof.Test262.TemporalDistance.Control.sameReceiver
#print axioms JsProof.Test262.TemporalDistance.Control.wrongDirection
#print axioms JsProof.Test262.TemporalDistance.Control.wrongCount
#print axioms JsProof.Test262.TemporalDistance.Control.wrongUnit
#print axioms JsProof.Test262.TemporalDistance.Control.invalidUnit
#print axioms JsProof.Test262.TemporalDistance.Control.unsupportedClock
#print axioms JsProof.Test262.TemporalDistance.Control.noTest
#print axioms JsProof.Test262.TemporalDistance.Control.shadow
#print axioms JsProof.Test262.TemporalDistance.Control.temporalDeadZone
#print axioms JsProof.Test262.TemporalDistance.Control.noCalendar
#print axioms JsProof.Test262.TemporalDistance.Control.wrongType
#print axioms JsProof.Test262.TemporalDistance.Control.withASI
#print axioms JsProof.Test262.TemporalDistance.Control.explicit
#print axioms JsProof.Test262.TemporalDistance.Control.swappedMethod
#print axioms JsProof.Test262.TemporalDistance.Control.extraSource
#print axioms JsProof.Test262.TemporalDistance.Control.negativeZero
#print axioms JsProof.Test262.TemporalDistance.Control.nonzeroClock
#print axioms JsProof.Test262.TemporalDistance.Control.effectInMessage
#print axioms JsProof.Test262.TemporalDistance.Control.wrongMember
#print axioms JsProof.Test262.TemporalDistance.Control.badExpected
#print axioms JsProof.Test262.TemporalDistance.Live.keep
#print axioms JsProof.Test262.TemporalDistance.Live.resolved
#print axioms JsProof.Test262.TemporalDistance.Example.live
#print axioms JsProof.Test262.TemporalDistance.reads
#print axioms JsProof.Test262.TemporalDistance.checked
#print axioms JsProof.Test262.TemporalDistance.copy
#print axioms JsProof.Test262.TemporalDistance.returns
#print axioms JsProof.Test262.TemporalDistance.invoked
#print axioms JsProof.Test262.TemporalDistance.Returns.recovers
#print axioms JsProof.Test262.TemporalDistance.Returns.exactFields
#print axioms JsProof.Test262.TemporalDistance.execute
#print axioms JsProof.Test262.TemporalDistance.known
#print axioms JsProof.Test262.TemporalDistance.realized
#print axioms JsProof.Test262.TemporalDistance.verified
#print axioms JsProof.Test262.TemporalDistance.Staged.join
#print axioms JsProof.Test262.TemporalDistance.Staged.finish
#print axioms JsProof.Test262.TemporalDistance.Staged.pass
