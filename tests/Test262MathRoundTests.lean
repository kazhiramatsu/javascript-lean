import Test262MathRound
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathRound.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : valid halfNumber.negate = false := by kernel_rfl
example : valid (.signed false ⟨4602678819172646911,by decide⟩) = false := by kernel_rfl
example : valid halfNumber = true := by kernel_rfl
example : valid (.ofInt 0) = true := by kernel_rfl
example : valid (NumberSpelling.round true 500000000000001 (-15)) = true := by kernel_rfl

example (x : Number) (h : Compared x) :
    Walk true 1000 x 5 none 996 (some (argument x true 1000)) :=
  walk (s:=true) none (Nat.le_refl _) (fun _ => Nat.le_refl 5)
    (show 5 + 996 = 1000+1 from rfl) h

example : inspect "for(var i=0;i<=8;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-8;i--){if(i===-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = some true := by kernel_rfl
example : inspect "for(var i=0;i<=8;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-8;i--){if(i===-5){x=-0.5;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = some false := by kernel_rfl
example : inspect "for(var i=0;i<=9;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-8;i--){if(i===-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = none := by kernel_rfl
example : inspect "for(var i=0;i<=8;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-8;i\n--){if(i===-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = none := by kernel_rfl
example : inspect "for(var i=0;i<=8;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.4),'edge');}for(i=-5;i>=-8;i--){if(i===-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = none := by kernel_rfl
example : inspect "for(var i=0;i<=8;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-8;i--){if(i==-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = none := by kernel_rfl
example : inspect "for(var i=0;i<=1001;i++){var x=i/10;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-1001;i--){if(i===-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = some false := by kernel_rfl
example : inspect "for(var i=0;i<=8;i++){var x=i/11;assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}for(i=-5;i>=-8;i--){if(i===-5){x=-0.500000000000001;}else{x=i/10.0;}assert.sameValue(Math.round(x),Math.floor(x+.5),'edge');}" = none := by kernel_rfl

end JsProof.Test262.MathRound.Tests

#print axioms JsProof.Test262.MathRound.factor_right
#print axioms JsProof.Test262.MathRound.subtract_left
#print axioms JsProof.Test262.MathRound.grid
#print axioms JsProof.Test262.MathRound.half
#print axioms JsProof.Test262.MathRound.grid_pos
#print axioms JsProof.Test262.MathRound.half_pos
#print axioms JsProof.Test262.MathRound.half_twice
#print axioms JsProof.Test262.MathRound.grid_half
#print axioms JsProof.Test262.MathRound.grid_point
#print axioms JsProof.Test262.MathRound.below
#print axioms JsProof.Test262.MathRound.magnitude
#print axioms JsProof.Test262.MathRound.exact
#print axioms JsProof.Test262.MathRound.near
#print axioms JsProof.Test262.MathRound.finite
#print axioms JsProof.Test262.MathRound.mode
#print axioms JsProof.Test262.MathRound.bias
#print axioms JsProof.Test262.MathRound.bias_lt
#print axioms JsProof.Test262.MathRound.strict_offset
#print axioms JsProof.Test262.MathRound.half_up
#print axioms JsProof.Test262.MathRound.half_down
#print axioms JsProof.Test262.MathRound.carry
#print axioms JsProof.Test262.MathRound.shifted_div
#print axioms JsProof.Test262.MathRound.bias_eval
#print axioms JsProof.Test262.MathRound.shiftedBy
#print axioms JsProof.Test262.MathRound.shift
#print axioms JsProof.Test262.MathRound.shift_choice
#print axioms JsProof.Test262.MathRound.shift_cases
#print axioms JsProof.Test262.MathRound.tenths
#print axioms JsProof.Test262.MathRound.Close
#print axioms JsProof.Test262.MathRound.Close.small
#print axioms JsProof.Test262.MathRound.Close.large
#print axioms JsProof.Test262.MathRound.shifted_pairs
#print axioms JsProof.Test262.MathRound.Close.plus
#print axioms JsProof.Test262.MathRound.Close.minus
#print axioms JsProof.Test262.MathRound.Close.shifted
#print axioms JsProof.Test262.MathRound.shift_small
#print axioms JsProof.Test262.MathRound.inputUnits
#print axioms JsProof.Test262.MathRound.input_close
#print axioms JsProof.Test262.MathRound.align
#print axioms JsProof.Test262.MathRound.input_exact
#print axioms JsProof.Test262.MathRound.shifted_exact
#print axioms JsProof.Test262.MathRound.Window
#print axioms JsProof.Test262.MathRound.widen
#print axioms JsProof.Test262.MathRound.Close.first
#print axioms JsProof.Test262.MathRound.Close.second
#print axioms JsProof.Test262.MathRound.between
#print axioms JsProof.Test262.MathRound.Window.bounds
#print axioms JsProof.Test262.MathRound.inside
#print axioms JsProof.Test262.MathRound.Window.result
#print axioms JsProof.Test262.MathRound.Close.stable
#print axioms JsProof.Test262.MathRound.offset_sub
#print axioms JsProof.Test262.MathRound.offset_choice
#print axioms JsProof.Test262.MathRound.offset_same
#print axioms JsProof.Test262.MathRound.stable
#print axioms JsProof.Test262.MathRound.halfNumber
#print axioms JsProof.Test262.MathRound.half_read
#print axioms JsProof.Test262.MathRound.shiftedNumber
#print axioms JsProof.Test262.MathRound.rerank
#print axioms JsProof.Test262.MathRound.joined
#print axioms JsProof.Test262.MathRound.numerator
#print axioms JsProof.Test262.MathRound.sum_half
#print axioms JsProof.Test262.MathRound.Compared
#print axioms JsProof.Test262.MathRound.valid
#print axioms JsProof.Test262.MathRound.valid_iff
#print axioms JsProof.Test262.MathRound.compared
#print axioms JsProof.Test262.MathRound.compare_tenth
#print axioms JsProof.Test262.MathRound.index
#print axioms JsProof.Test262.MathRound.delta
#print axioms JsProof.Test262.MathRound.abs_index
#print axioms JsProof.Test262.MathRound.small
#print axioms JsProof.Test262.MathRound.advance
#print axioms JsProof.Test262.MathRound.added
#print axioms JsProof.Test262.MathRound.test
#print axioms JsProof.Test262.MathRound.test_iff
#print axioms JsProof.Test262.MathRound.selected
#print axioms JsProof.Test262.MathRound.selected_iff
#print axioms JsProof.Test262.MathRound.argument
#print axioms JsProof.Test262.MathRound.Assigned
#print axioms JsProof.Test262.MathRound.Iteration
#print axioms JsProof.Test262.MathRound.regular
#print axioms JsProof.Test262.MathRound.iteration
#print axioms JsProof.Test262.MathRound.Walk
#print axioms JsProof.Test262.MathRound.Walk.unique
#print axioms JsProof.Test262.MathRound.last
#print axioms JsProof.Test262.MathRound.walk
#print axioms JsProof.Test262.MathRound.Walk.initial
#print axioms JsProof.Test262.MathRound.Tokens
#print axioms JsProof.Test262.MathRound.lex
#print axioms JsProof.Test262.MathRound.Program
#print axioms JsProof.Test262.MathRound.division
#print axioms JsProof.Test262.MathRound.assertionEnd
#print axioms JsProof.Test262.MathRound.parse
#print axioms JsProof.Test262.MathRound.approved
#print axioms JsProof.Test262.MathRound.Runs
#print axioms JsProof.Test262.MathRound.approved_iff
#print axioms JsProof.Test262.MathRound.Pass
#print axioms JsProof.Test262.MathRound.verified
#print axioms JsProof.Test262.MathRound.Pass.replay
#print axioms JsProof.Test262.MathRound.Pass.results
