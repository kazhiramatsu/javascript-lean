import Test262Reflexivity
import Test262TypedNaNCompare

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedNaNCompare.Checks
open Objects Values

example : verify ⟨.fill,3⟩ = true := by kernel_rfl
example : verify ⟨.fill,4⟩ = false := by kernel_rfl
example : verify ⟨.define,1⟩ = true := by kernel_rfl
example : verify ⟨.assign,0⟩ = false := by kernel_rfl
example : precision (TypedArrayFamily.address .constructor .int32) = none := by kernel_rfl

def checkClaim (s : String) :=
  match lexAll s with
  | .ok ts => (Read.claim .assign "samples" ts).isSome
  | _ => false

example : checkClaim
    "assert(samples[i]!==samples[i], `The result of \\`(samples[i] !== samples[i])\\` is true (${precision} precision)`);"
    = true := by kernel_rfl
example : checkClaim
    "assert(samples[i]!==samples[i], `The result of \\`(samples[i] !== samples[i])\\` is true (${precision++} precision)`);"
    = false := by kernel_rfl
example : checkClaim
    "assert(samples[i]!==controls[i], `The result of \\`(samples[i] !== samples[i])\\` is true (${precision} precision)`);"
    = false := by kernel_rfl

def left (flagged : Bool) : DataViews.Update := TypedColumn.update
  (sample .assign .float32 .resizable) true 0 2143289344 flagged

def layerA : DataViews.Bytes :=
  DataViews.Overlay.applyTo DataViews.zeros (fun _ => 2143289344) [left true]
def layerB : DataViews.Bytes :=
  DataViews.Overlay.applyTo layerA (fun _ => 2143289345) [left true]
example : layerA TypedArrayStates.bufferId 0 = 0 := by kernel_rfl
example : layerB TypedArrayStates.bufferId 0 = 1 := by kernel_rfl
example : (left true).format.decode ((left true).span.read layerB) = .primitive (.number .nan) :=
  by kernel_rfl

#print axioms JsProof.Test262.TypedNaNCompare.passBoth
#print axioms JsProof.Test262.TypedNaNCompare.compared
#print axioms JsProof.Test262.TypedNaNCompare.fresh
#print axioms JsProof.Test262.TypedNaNCompare.indexed
#print axioms JsProof.Objects.DataViews.Overlay.covered
end JsProof.Test262.TypedNaNCompare.Checks
