import Test262IntlTemporalWall

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.IntlTemporalWall.Tests
open Objects
open Intl.TemporalWall
open Intl.Options (ascii)
open IntlTemporalEra (Form)

def accepted (raw : String) : Bool :=
  match lexAll raw with
  | .ok ts => match helper false ts with
    | some [] => true
    | _ => false
  | .error _ => false

def make (gap before : String) :=
  "function find_part(parts,expected_type){return" ++ gap ++ "parts.find(({type})" ++
    before ++ "=> type===expected_type).value;}"
example : accepted (make " " "") = true := by kernel_rfl
example : accepted (make "\n" "") = false := by kernel_rfl
example : accepted (make " " "\r") = false := by kernel_rfl
example : accepted (make " " "" ++ ";") = false := by kernel_rfl

def correct (m : Form) : Program := ⟨m,calls.map (expected m)⟩
example : Passed (correct ⟨true,false⟩) := verified (by kernel_rfl)
example : Passed (correct ⟨false,true⟩) := verified (by kernel_rfl)
example : verify ⟨⟨true,true⟩,(correct ⟨true,false⟩).assertions⟩ = false := by kernel_rfl
example : verify ⟨⟨false,true⟩,.field (ascii "day") none (ascii "31")::
    (correct ⟨false,true⟩).assertions.tail⟩ = false := by kernel_rfl

example : text .wall true .time =
    ascii "12:00 PM" ++ [8201,8211,8201] ++ ascii "2:00 AM" := by kernel_rfl
example : rows .shift true .time = rows .wall true .time := unchanged _
example : included (text .shift false .day) (ascii "30") = .flag false := (firstWrong _).1
example : find true .apia (rows .shift true .day) = some (ascii "31") := (firstWrong _).2
example : included (text .shift true .hour) (ascii "2:00") = .flag true := laterWrong.1
example : included (text .shift true .hour) (ascii "3:00") = .flag true := laterWrong.2.1
example : included (text .wall true .hour) (ascii "3:00") = .flag false := ruledOut _ .hour
example : find true .la (rows .wall true .hour) = some (ascii "2") := by kernel_rfl
end JsProof.Test262.IntlTemporalWall.Tests

#print axioms JsProof.Test262.IntlTemporalWall.passBoth
#print axioms JsProof.Test262.IntlTemporalWall.verified
#print axioms JsProof.Test262.IntlTemporalWall.initialFailure
#print axioms JsProof.Test262.IntlTemporalWall.success
#print axioms JsProof.Test262.IntlTemporalWall.all
#print axioms JsProof.Test262.IntlTemporalWall.construct
#print axioms JsProof.Test262.IntlTemporalWall.distinct
#print axioms JsProof.Test262.IntlTemporalWall.invocation
#print axioms JsProof.Objects.Intl.TemporalWall.parsed
#print axioms JsProof.Objects.Intl.TemporalWall.valid
#print axioms JsProof.Objects.Intl.TemporalWall.wallClock
#print axioms JsProof.Objects.Intl.TemporalWall.ignores
#print axioms JsProof.Objects.Intl.TemporalWall.reverseTime
#print axioms JsProof.Objects.Intl.TemporalWall.forwardDate
#print axioms JsProof.Objects.Intl.TemporalWall.found
#print axioms JsProof.Objects.Intl.TemporalWall.ruledOut
#print axioms JsProof.Objects.Intl.TemporalWall.firstWrong
#print axioms JsProof.Objects.Intl.TemporalWall.laterWrong
#print axioms JsProof.Objects.Intl.TemporalWall.unchanged
