import Test262WhileLabel
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WhileLabel.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def nest (target sign : String) :=
  "do_out:do {var __in__do__before__break='v';do_in:do{" ++
  "var __in__do__IN__before__break='w';break" ++ target ++ ";" ++
  "var __in__do__IN__after__break='z';}while(true);" ++
  "var __in__do__after__break='k';}while(1==0);" ++
  "if(!(__in__do__before__break&&__in__do__IN__before__break&&" ++
  "!__in__do__IN__after__break&&" ++ sign ++ "__in__do__after__break))" ++
  "{throw new Test262Error('failed');}"

theorem bypass : accepted (nest " do_out" "!") = true := by kernel_rfl

def countSample (start cut : String) :=
  "var i=" ++ start ++ ";woohoo:{while(true){i++;if(i==" ++ cut ++
  "){break woohoo;throw new Test262Error('in');}}throw new Test262Error('out');}" ++
  "assert.sameValue(i,7);"

theorem reaches : accepted (countSample "3" "7") = true := by kernel_rfl

theorem nearest : accepted (nest "" "") = true := by kernel_rfl

theorem localTarget : accepted (nest " do_in" "") = true := by kernel_rfl

theorem badExpectation : accepted (nest " do_in" "!") = false := by kernel_rfl

theorem brokenTarget : accepted (nest " do_other" "!") = false := by kernel_rfl

theorem lineBreak : accepted (nest "\ndo_out" "!") = false := by kernel_rfl

theorem late : accepted (countSample "7" "7") = false := by kernel_rfl

theorem changed : accepted (countSample "3" "8") = false := by kernel_rfl

theorem extra : accepted (countSample "3" "7" ++ "i++;") = false := by kernel_rfl

end JsProof.Test262.WhileLabel.Tests

#print axioms JsProof.Test262.WhileLabel.transfer
#print axioms JsProof.Test262.WhileLabel.appendError
#print axioms JsProof.Test262.WhileLabel.body
#print axioms JsProof.Test262.WhileLabel.counter
#print axioms JsProof.Test262.WhileLabel.destination
#print axioms JsProof.Test262.WhileLabel.Rank
#print axioms JsProof.Test262.WhileLabel.countdown
#print axioms JsProof.Test262.WhileLabel.tests
#print axioms JsProof.Test262.WhileLabel.counted
#print axioms JsProof.Test262.WhileLabel.labelExit
#print axioms JsProof.Test262.WhileLabel.skipped
#print axioms JsProof.Test262.WhileLabel.precise
#print axioms JsProof.Test262.WhileLabel.Field
#print axioms JsProof.Test262.WhileLabel.Store
#print axioms JsProof.Test262.WhileLabel.put
#print axioms JsProof.Test262.WhileLabel.Command
#print axioms JsProof.Test262.WhileLabel.sequence
#print axioms JsProof.Test262.WhileLabel.declare
#print axioms JsProof.Test262.WhileLabel.label
#print axioms JsProof.Test262.WhileLabel.Inner
#print axioms JsProof.Test262.WhileLabel.Inner.written
#print axioms JsProof.Test262.WhileLabel.Inner.body
#print axioms JsProof.Test262.WhileLabel.Inner.code
#print axioms JsProof.Test262.WhileLabel.Inner.exit
#print axioms JsProof.Test262.WhileLabel.Inner.out
#print axioms JsProof.Test262.WhileLabel.Inner.stops
#print axioms JsProof.Test262.WhileLabel.Inner.steps
#print axioms JsProof.Test262.WhileLabel.Inner.finish
#print axioms JsProof.Test262.WhileLabel.Inner.effect
#print axioms JsProof.Test262.WhileLabel.Nest
#print axioms JsProof.Test262.WhileLabel.Nest.condition
#print axioms JsProof.Test262.WhileLabel.Nest.start
#print axioms JsProof.Test262.WhileLabel.Nest.mid
#print axioms JsProof.Test262.WhileLabel.Nest.endState
#print axioms JsProof.Test262.WhileLabel.Nest.begin
#print axioms JsProof.Test262.WhileLabel.Nest.body
#print axioms JsProof.Test262.WhileLabel.Nest.code
#print axioms JsProof.Test262.WhileLabel.Nest.ready
#print axioms JsProof.Test262.WhileLabel.Nest.first
#print axioms JsProof.Test262.WhileLabel.Nest.further
#print axioms JsProof.Test262.WhileLabel.Nest.outer_break
#print axioms JsProof.Test262.WhileLabel.Nest.local_post
#print axioms JsProof.Test262.WhileLabel.Nest.local_pre
#print axioms JsProof.Test262.WhileLabel.compare
#print axioms JsProof.Test262.WhileLabel.checkCount
#print axioms JsProof.Test262.WhileLabel.Counted
#print axioms JsProof.Test262.WhileLabel.count_iff
#print axioms JsProof.Test262.WhileLabel.guardTest
#print axioms JsProof.Test262.WhileLabel.guarded
#print axioms JsProof.Test262.WhileLabel.guard_iff
#print axioms JsProof.Test262.WhileLabel.done
#print axioms JsProof.Test262.WhileLabel.checkNest
#print axioms JsProof.Test262.WhileLabel.Nested
#print axioms JsProof.Test262.WhileLabel.nest_iff
#print axioms JsProof.Test262.WhileLabel.Program
#print axioms JsProof.Test262.WhileLabel.check
#print axioms JsProof.Test262.WhileLabel.Observed
#print axioms JsProof.Test262.WhileLabel.check_iff
#print axioms JsProof.Test262.WhileLabel.lex
#print axioms JsProof.Test262.WhileLabel.slot
#print axioms JsProof.Test262.WhileLabel.write
#print axioms JsProof.Test262.WhileLabel.readTarget
#print axioms JsProof.Test262.WhileLabel.inside
#print axioms JsProof.Test262.WhileLabel.nestedBody
#print axioms JsProof.Test262.WhileLabel.condition
#print axioms JsProof.Test262.WhileLabel.verify
#print axioms JsProof.Test262.WhileLabel.nested
#print axioms JsProof.Test262.WhileLabel.forever
#print axioms JsProof.Test262.WhileLabel.stopAt
#print axioms JsProof.Test262.WhileLabel.block
#print axioms JsProof.Test262.WhileLabel.parse
#print axioms JsProof.Test262.WhileLabel.Pass
#print axioms JsProof.Test262.WhileLabel.pass_both
#print axioms JsProof.Test262.WhileLabel.replay
#print axioms JsProof.Test262.WhileLabel.Tests.bypass
#print axioms JsProof.Test262.WhileLabel.Tests.reaches
#print axioms JsProof.Test262.WhileLabel.Tests.nearest
#print axioms JsProof.Test262.WhileLabel.Tests.localTarget
#print axioms JsProof.Test262.WhileLabel.Tests.badExpectation
#print axioms JsProof.Test262.WhileLabel.Tests.brokenTarget
#print axioms JsProof.Test262.WhileLabel.Tests.lineBreak
#print axioms JsProof.Test262.WhileLabel.Tests.late
#print axioms JsProof.Test262.WhileLabel.Tests.changed
#print axioms JsProof.Test262.WhileLabel.Tests.extra
