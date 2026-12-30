import Test262TargetLines
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.TargetLines.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\n" = some true := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*x*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\n" = none := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n. target;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\n" = none := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.;target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\n" = none := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withSLDC,\"after\");\n" = none := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,undefined,\"after\");\n" = some false := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,withSpaces,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\n" = some false := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\n" = none := by kernel_rfl
example : inspect "var newTarget=null;\nvar withSpaces=function(){newTarget=new.target;};\nwithSpaces();assert.sameValue(newTarget,undefined,\"before\");\nnew withSpaces();assert.sameValue(newTarget,withSpaces,\"after\");\nnewTarget=null;\nvar withLineBreaks=function(){newTarget=new\n.\ntarget;};\nwithLineBreaks();assert.sameValue(newTarget,undefined,\"before\");\nnew withLineBreaks();assert.sameValue(newTarget,withLineBreaks,\"after\");\nvar withSLDC=function(){newTarget=new/*x*/./*x*/target;};\nwithSLDC();assert.sameValue(newTarget,undefined,\"before\");\nnew withSLDC();assert.sameValue(newTarget,withSLDC,\"after\");\nvar withMLC=function(){newTarget=new/*\nx*/./*\nx*/target;};\nwithMLC();assert.sameValue(newTarget,undefined,\"before\");\nnew withMLC();assert.sameValue(newTarget,withMLC,\"after\");\nwithMLC();" = none := by kernel_rfl

end JsProof.Test262.TargetLines.Tests

#print axioms JsProof.Test262.TargetLines.extend
#print axioms JsProof.Test262.TargetLines.vars
#print axioms JsProof.Test262.TargetLines.start
#print axioms JsProof.Test262.TargetLines.Reserved
#print axioms JsProof.Test262.TargetLines.reserved
#print axioms JsProof.Test262.TargetLines.State
#print axioms JsProof.Test262.TargetLines.write
#print axioms JsProof.Test262.TargetLines.State.slotValue
#print axioms JsProof.Test262.TargetLines.first
#print axioms JsProof.Test262.TargetLines.bound
#print axioms JsProof.Test262.TargetLines.applied
#print axioms JsProof.Test262.TargetLines.born
#print axioms JsProof.Test262.TargetLines.observed
#print axioms JsProof.Test262.TargetLines.Pair
#print axioms JsProof.Test262.TargetLines.Valid
#print axioms JsProof.Test262.TargetLines.checked
#print axioms JsProof.Test262.TargetLines.one
#print axioms JsProof.Test262.TargetLines.two
#print axioms JsProof.Test262.TargetLines.three
#print axioms JsProof.Test262.TargetLines.four
#print axioms JsProof.Test262.TargetLines.Complete
#print axioms JsProof.Test262.TargetLines.complete
#print axioms JsProof.Test262.TargetLines.lex
#print axioms JsProof.Test262.TargetLines.Checks
#print axioms JsProof.Test262.TargetLines.Program
#print axioms JsProof.Test262.TargetLines.value
#print axioms JsProof.Test262.TargetLines.Checks.good
#print axioms JsProof.Test262.TargetLines.Checks.Correct
#print axioms JsProof.Test262.TargetLines.Checks.correct
#print axioms JsProof.Test262.TargetLines.approved
#print axioms JsProof.Test262.TargetLines.Observed
#print axioms JsProof.Test262.TargetLines.evaluated
#print axioms JsProof.Test262.TargetLines.target
#print axioms JsProof.Test262.TargetLines.whitespace
#print axioms JsProof.Test262.TargetLines.assertion
#print axioms JsProof.Test262.TargetLines.pair
#print axioms JsProof.Test262.TargetLines.parse
#print axioms JsProof.Test262.TargetLines.Pass
#print axioms JsProof.Test262.TargetLines.verified
#print axioms JsProof.Test262.TargetLines.Pass.replay
