import Test262ClassicForTrap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ClassicForTrap.Tests

def accepted (src : String) : Bool :=
  match ClassicForLabel.lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def trap (msg : String) :=
  "(function(){throw '" ++ msg ++ "'})()"

def raises := "throw new Test262Error('bad');"

def rescue (expected : String) :=
  raises ++ "}catch(e){if(e!=='" ++ expected ++ "'){" ++ raises ++ "}}"

def trial (err : String) :=
  "try{for(" ++ trap "first" ++ ";;" ++ trap "last" ++ "){throw 'body';}" ++ rescue err

def sample (a b : String) :=
  "var __in__NotInExpression__,__in__NotInExpression__2,__in__for;" ++
  "try{for((function(){__in__NotInExpression__='a';__in__NotInExpression__2='b';})();" ++
  trap "test" ++ ";" ++ trap "unreached" ++ "){__in__for='v';}" ++ rescue "test" ++
  "if((__in__NotInExpression__!=='" ++ a ++ "')&(__in__NotInExpression__2!=='" ++
  b ++ "')){" ++ raises ++ "}if(typeof __in__for!=='undefined'){" ++
  "throw new Test262Error('bad'+typeof __in__for);}"

theorem init : accepted (trial "first") = true := by kernel_rfl

theorem noIncrement : accepted (trial "last") = false := by kernel_rfl

theorem oneMatches : accepted (sample "a" "changed") = true := by kernel_rfl

theorem neitherMatches : accepted (sample "changed" "changed") = false := by kernel_rfl

def counter (expect : String) :=
  "var __in__for=0; try{for(;;){if(++__in__for>2)throw 3;}}" ++
  "catch(e){if(e!==3){" ++ raises ++ "}}" ++
  "if(__in__for!==" ++ expect ++ "){throw new Test262Error('bad'+__in__for);}"

theorem lastTick : accepted (counter "3") = true := by kernel_rfl

theorem wrongCount : accepted (counter "2") = false := by kernel_rfl

theorem earlyBody :
    accepted ("try{for(;;" ++ trap "increment" ++ "){throw 'body';}" ++ rescue "body") =
    true := by kernel_rfl

theorem reached :
    accepted ("try{for(;;" ++ trap "increment" ++ "){var __in__for='v';}" ++
      rescue "increment" ++ "if(__in__for!=='v'){throw new Test262Error('bad'+__in__for);}") =
    true := by kernel_rfl

theorem notReached :
    accepted ("try{for(" ++ trap "here" ++ ";;){var in_for='v';}" ++ rescue "here" ++
      "if(in_for!==undefined){throw new Test262Error('bad'+in_for);}") = true := by kernel_rfl

theorem asi : accepted ("try{for(;;){throw\n'x';}" ++ rescue "x") = false := by kernel_rfl

theorem suffix : accepted (trial "first" ++ ";") = false := by kernel_rfl


end JsProof.Test262.ClassicForTrap.Tests

#print axioms JsProof.Test262.ClassicForTrap.Slots
#print axioms JsProof.Test262.ClassicForTrap.Frame
#print axioms JsProof.Test262.ClassicForTrap.fail
#print axioms JsProof.Test262.ClassicForTrap.raised
#print axioms JsProof.Test262.ClassicForTrap.throwing
#print axioms JsProof.Test262.ClassicForTrap.flags
#print axioms JsProof.Test262.ClassicForTrap.setBody
#print axioms JsProof.Test262.ClassicForTrap.Setup
#print axioms JsProof.Test262.ClassicForTrap.Work
#print axioms JsProof.Test262.ClassicForTrap.Setup.run
#print axioms JsProof.Test262.ClassicForTrap.Work.run
#print axioms JsProof.Test262.ClassicForTrap.tested
#print axioms JsProof.Test262.ClassicForTrap.changed
#print axioms JsProof.Test262.ClassicForTrap.machine
#print axioms JsProof.Test262.ClassicForTrap.failed
#print axioms JsProof.Test262.ClassicForTrap.first
#print axioms JsProof.Test262.ClassicForTrap.second
#print axioms JsProof.Test262.ClassicForTrap.third
#print axioms JsProof.Test262.ClassicForTrap.fourth
#print axioms JsProof.Test262.ClassicForTrap.counted
#print axioms JsProof.Test262.ClassicForTrap.nextCount
#print axioms JsProof.Test262.ClassicForTrap.exercise
#print axioms JsProof.Test262.ClassicForTrap.spinning
#print axioms JsProof.Test262.ClassicForTrap.invariant
#print axioms JsProof.Test262.ClassicForTrap.caughtAt
#print axioms JsProof.Test262.ClassicForTrap.finish_count
#print axioms JsProof.Test262.ClassicForTrap.one_more
#print axioms JsProof.Test262.ClassicForTrap.counted_trace
#print axioms JsProof.Test262.ClassicForTrap.count_exact
#print axioms JsProof.Test262.ClassicForTrap.Code
#print axioms JsProof.Test262.ClassicForTrap.Code.loop
#print axioms JsProof.Test262.ClassicForTrap.Code.cost
#print axioms JsProof.Test262.ClassicForTrap.Code.stage
#print axioms JsProof.Test262.ClassicForTrap.Code.reason
#print axioms JsProof.Test262.ClassicForTrap.Code.store
#print axioms JsProof.Test262.ClassicForTrap.Code.result
#print axioms JsProof.Test262.ClassicForTrap.complete
#print axioms JsProof.Test262.ClassicForTrap.characterize
#print axioms JsProof.Test262.ClassicForTrap.catchValue
#print axioms JsProof.Test262.ClassicForTrap.caught
#print axioms JsProof.Test262.ClassicForTrap.under_budget
#print axioms JsProof.Test262.ClassicForTrap.Guard
#print axioms JsProof.Test262.ClassicForTrap.Guard.check
#print axioms JsProof.Test262.ClassicForTrap.Guard.Holds
#print axioms JsProof.Test262.ClassicForTrap.bitwise
#print axioms JsProof.Test262.ClassicForTrap.guards
#print axioms JsProof.Test262.ClassicForTrap.Program
#print axioms JsProof.Test262.ClassicForTrap.check
#print axioms JsProof.Test262.ClassicForTrap.Observed
#print axioms JsProof.Test262.ClassicForTrap.check_iff
#print axioms JsProof.Test262.ClassicForTrap.catchHead
#print axioms JsProof.Test262.ClassicForTrap.catchEnd
#print axioms JsProof.Test262.ClassicForTrap.throwText
#print axioms JsProof.Test262.ClassicForTrap.functionHead
#print axioms JsProof.Test262.ClassicForTrap.call
#print axioms JsProof.Test262.ClassicForTrap.maybeCall
#print axioms JsProof.Test262.ClassicForTrap.write
#print axioms JsProof.Test262.ClassicForTrap.globals
#print axioms JsProof.Test262.ClassicForTrap.fields
#print axioms JsProof.Test262.ClassicForTrap.ordinary
#print axioms JsProof.Test262.ClassicForTrap.ifName
#print axioms JsProof.Test262.ClassicForTrap.guardEnd
#print axioms JsProof.Test262.ClassicForTrap.spin
#print axioms JsProof.Test262.ClassicForTrap.written
#print axioms JsProof.Test262.ClassicForTrap.post
#print axioms JsProof.Test262.ClassicForTrap.parse
#print axioms JsProof.Test262.ClassicForTrap.ResultAt
#print axioms JsProof.Test262.ClassicForTrap.result_iff
#print axioms JsProof.Test262.ClassicForTrap.Pass
#print axioms JsProof.Test262.ClassicForTrap.pass_both
#print axioms JsProof.Test262.ClassicForTrap.replay
#print axioms JsProof.Test262.ClassicForTrap.Tests.init
#print axioms JsProof.Test262.ClassicForTrap.Tests.noIncrement
#print axioms JsProof.Test262.ClassicForTrap.Tests.oneMatches
#print axioms JsProof.Test262.ClassicForTrap.Tests.neitherMatches
#print axioms JsProof.Test262.ClassicForTrap.Tests.lastTick
#print axioms JsProof.Test262.ClassicForTrap.Tests.wrongCount
#print axioms JsProof.Test262.ClassicForTrap.Tests.earlyBody
#print axioms JsProof.Test262.ClassicForTrap.Tests.reached
#print axioms JsProof.Test262.ClassicForTrap.Tests.notReached
#print axioms JsProof.Test262.ClassicForTrap.Tests.asi
#print axioms JsProof.Test262.ClassicForTrap.Tests.suffix
