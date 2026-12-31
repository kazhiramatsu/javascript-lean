import Test262IntlTemporalOverlap

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.IntlTemporalOverlap.Tests
open Objects
open Intl.TemporalOverlap
open Intl.Options (ascii)

def hist : List Check → Nat × Nat × Nat
  | [] => (0,0,0)
  | x::xs =>
    let (a,b,c) := hist xs
    match x with
    | .throws => (a+1,b,c)
    | .compare true _ => (a,b+1,c)
    | .compare false _ => (a,b,c+1)
example : hist predictions = (11,22,3) := by kernel_rfl

example : forecast .year (.plain .monthDay) = .throws := by kernel_rfl
example : forecast .long (.plain .time) = .compare true .wallTime := by kernel_rfl
example : forecast .long (.plain .dateTime) = .compare false (.date .long) := by kernel_rfl
example : forecast .combined (.plain .date) = .compare true (.date .month) := by kernel_rfl
example : forecast .combined (.plain .dateTime) = .compare true (.date .combined) :=
  by kernel_rfl

def recognises (s : String) :=
  match lexAll s with
  | .ok ts => match compare ⟨true,true⟩ .year (.plain .monthDay) ts with
    | some (.throws,[]) => true
    | _ => false
  | _ => false

example : recognises "assert.throws(TypeError, () => yearFormatter.formatRangeToParts(plainMonthDay,plainMonthDay),'edge');" = true := by kernel_rfl
example : recognises "assert.throws(TypeError, ()\n=> yearFormatter.formatRangeToParts(plainMonthDay,plainMonthDay),'edge');" = false := by kernel_rfl
example : recognises "assert.throws(TypeError, () => yearFormatter.formatRangeToParts(plainMonthDay,plainTime),'edge');" = false := by kernel_rfl

def acceptsBig (s : String) :=
  match lexAll s with
  | .ok [⟨.word n,_⟩,⟨.semi,_⟩] => decide (n = million)
  | _ => false

example : acceptsBig "1_000_000n;" = true := by kernel_rfl
example : acceptsBig "1_000_001n;" = false := by kernel_rfl
example : acceptsBig "1_000_000nx;" = false := by kernel_rfl

def row : Intl.DatePlain.Entry := ⟨.column .month,ascii "09"⟩
example : Serialized true [row]
    (ascii "[{\"type\":\"month\",\"value\":\"09\",\"source\":\"shared\"}]") := by
  refine ⟨((image true [row]).allocate (Reviver.root 0 (.object 2))).2,JSONWrite.start_iff.mp ?_⟩
  kernel_rfl

example : Serialized false [row]
    (ascii "[{\"type\":\"month\",\"value\":\"09\"}]") := by
  refine ⟨((image false [row]).allocate (Reviver.root 0 (.object 2))).2,JSONWrite.start_iff.mp ?_⟩
  kernel_rfl

end JsProof.Test262.IntlTemporalOverlap.Tests

#print axioms JsProof.Test262.IntlTemporalOverlap.passBoth
#print axioms JsProof.Test262.IntlTemporalOverlap.verified
