import Test262TemplateTail
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.TemplateTail.Tests

def valid (src : String) :=
  match lex src with
  | .error _ => false
  | .ok ts => (parse ts).isSome

def sample (sep : String) (operand := "n-1") :=
  "(function(){var finished=false;function f(_,n){if(n===0){finished=true;return;}" ++
  "return"++sep++"f`${"++operand++"}`;}f(null,$MAX_ITERATIONS);return finished;}());"

theorem strictReturn : valid (sample " ") = true := by kernel_rfl
theorem lineBreak : valid (sample "\n") = false := by kernel_rfl

theorem parsed : helper "/* annotation */var $MAX_ITERATIONS = 100000;" = some count := by kernel_rfl
theorem tooSmall : helper "var $MAX_ITERATIONS = 99999;" = some count → False := by
  intro h
  cases h

theorem tooLarge : helper "var $MAX_ITERATIONS = 100001;" = some count → False := by
  intro h
  cases h

theorem misspelt : helper "var $MAX_ITERATION = 100000;" = none := by kernel_rfl
theorem overwritten : helper "var $MAX_ITERATIONS = 100000; $MAX_ITERATIONS = 0;" = none := by kernel_rfl
theorem noDecrease : valid (sample " " "n-0") = false := by kernel_rfl

theorem two : execute .member 2 [] 3 = some (GeneratorMeta.flag true,[]) :=
  (arbitrary .member [] (n := 2) (by decide)).starting.1
theorem budget : execute .factory 2 [] 2 = none :=
  (arbitrary .factory [] (n := 2) (by decide)).starting.2


end JsProof.Test262.TemplateTail.Tests

#print axioms JsProof.Test262.TemplateTail.limit
#print axioms JsProof.Test262.TemplateTail.test_zero
#print axioms JsProof.Test262.TemplateTail.positive_sign
#print axioms JsProof.Test262.TemplateTail.scaled
#print axioms JsProof.Test262.TemplateTail.minusOne
#print axioms JsProof.Test262.TemplateTail.precursor
#print axioms JsProof.Test262.TemplateTail.predecessor
#print axioms JsProof.Test262.TemplateTail.Program
#print axioms JsProof.Test262.TemplateTail.Position
#print axioms JsProof.Test262.TemplateTail.tail
#print axioms JsProof.Test262.TemplateTail.positions
#print axioms JsProof.Test262.TemplateTail.Label
#print axioms JsProof.Test262.TemplateTail.Stack
#print axioms JsProof.Test262.TemplateTail.Action
#print axioms JsProof.Test262.TemplateTail.transition
#print axioms JsProof.Test262.TemplateTail.stages
#print axioms JsProof.Test262.TemplateTail.schedule
#print axioms JsProof.Test262.TemplateTail.perform
#print axioms JsProof.Test262.TemplateTail.transfer
#print axioms JsProof.Test262.TemplateTail.Within
#print axioms JsProof.Test262.TemplateTail.Program.extra
#print axioms JsProof.Test262.TemplateTail.bounded
#print axioms JsProof.Test262.TemplateTail.Within.executed
#print axioms JsProof.Test262.TemplateTail.driver
#print axioms JsProof.Test262.TemplateTail.getter
#print axioms JsProof.Test262.TemplateTail.setup
#print axioms JsProof.Test262.TemplateTail.captured
#print axioms JsProof.Test262.TemplateTail.functions
#print axioms JsProof.Test262.TemplateTail.Context
#print axioms JsProof.Test262.TemplateTail.activate
#print axioms JsProof.Test262.TemplateTail.current
#print axioms JsProof.Test262.TemplateTail.getF
#print axioms JsProof.Test262.TemplateTail.select
#print axioms JsProof.Test262.TemplateTail.selected
#print axioms JsProof.Test262.TemplateTail.closed
#print axioms JsProof.Test262.TemplateTail.factory_return
#print axioms JsProof.Test262.TemplateTail.site
#print axioms JsProof.Test262.TemplateTail.parts
#print axioms JsProof.Test262.TemplateTail.hot
#print axioms JsProof.Test262.TemplateTail.Ready
#print axioms JsProof.Test262.TemplateTail.allocated_site
#print axioms JsProof.Test262.TemplateTail.valid
#print axioms JsProof.Test262.TemplateTail.reuse
#print axioms JsProof.Test262.TemplateTail.once
#print axioms JsProof.Test262.TemplateTail.Stop
#print axioms JsProof.Test262.TemplateTail.Outcome
#print axioms JsProof.Test262.TemplateTail.finish
#print axioms JsProof.Test262.TemplateTail.invoke
#print axioms JsProof.Test262.TemplateTail.step
#print axioms JsProof.Test262.TemplateTail.last
#print axioms JsProof.Test262.TemplateTail.replace
#print axioms JsProof.Test262.TemplateTail.stop
#print axioms JsProof.Test262.TemplateTail.continues
#print axioms JsProof.Test262.TemplateTail.next
#print axioms JsProof.Test262.TemplateTail.Transfer
#print axioms JsProof.Test262.TemplateTail.transferred
#print axioms JsProof.Test262.TemplateTail.Transfer.stepResult
#print axioms JsProof.Test262.TemplateTail.Preserves
#print axioms JsProof.Test262.TemplateTail.contexts
#print axioms JsProof.Test262.TemplateTail.Transfer.keeps
#print axioms JsProof.Test262.TemplateTail.Transfer.bounded
#print axioms JsProof.Test262.TemplateTail.Completes
#print axioms JsProof.Test262.TemplateTail.run
#print axioms JsProof.Test262.TemplateTail.Completes.sufficient
#print axioms JsProof.Test262.TemplateTail.Completes.insufficient
#print axioms JsProof.Test262.TemplateTail.Completes.exact
#print axioms JsProof.Test262.TemplateTail.Completes.unique
#print axioms JsProof.Test262.TemplateTail.finalWorld
#print axioms JsProof.Test262.TemplateTail.all_inputs
#print axioms JsProof.Test262.TemplateTail.initializeHelper
#print axioms JsProof.Test262.TemplateTail.helpers
#print axioms JsProof.Test262.TemplateTail.installed
#print axioms JsProof.Test262.TemplateTail.begin
#print axioms JsProof.Test262.TemplateTail.entry
#print axioms JsProof.Test262.TemplateTail.started
#print axioms JsProof.Test262.TemplateTail.resume
#print axioms JsProof.Test262.TemplateTail.finishWorld
#print axioms JsProof.Test262.TemplateTail.finalState
#print axioms JsProof.Test262.TemplateTail.execute
#print axioms JsProof.Test262.TemplateTail.Execution
#print axioms JsProof.Test262.TemplateTail.arbitrary
#print axioms JsProof.Test262.TemplateTail.Execution.budget
#print axioms JsProof.Test262.TemplateTail.Execution.starting
#print axioms JsProof.Test262.TemplateTail.lex
#print axioms JsProof.Test262.TemplateTail.count
#print axioms JsProof.Test262.TemplateTail.iterations
#print axioms JsProof.Test262.TemplateTail.helper
#print axioms JsProof.Test262.TemplateTail.Helper
#print axioms JsProof.Test262.TemplateTail.helper_iff
#print axioms JsProof.Test262.TemplateTail.Read.factory
#print axioms JsProof.Test262.TemplateTail.Read.tag
#print axioms JsProof.Test262.TemplateTail.Read.operand
#print axioms JsProof.Test262.TemplateTail.Read.script
#print axioms JsProof.Test262.TemplateTail.parse
#print axioms JsProof.Test262.TemplateTail.parse_iff
#print axioms JsProof.Test262.TemplateTail.Pass
#print axioms JsProof.Test262.TemplateTail.pass
#print axioms JsProof.Test262.TemplateTail.replay
#print axioms JsProof.Test262.TemplateTail.Pass.result
#print axioms JsProof.Test262.TemplateTail.Pass.fixed
#print axioms JsProof.Test262.TemplateTail.Tests.strictReturn
#print axioms JsProof.Test262.TemplateTail.Tests.lineBreak
#print axioms JsProof.Test262.TemplateTail.Tests.parsed
#print axioms JsProof.Test262.TemplateTail.Tests.tooSmall
#print axioms JsProof.Test262.TemplateTail.Tests.tooLarge
#print axioms JsProof.Test262.TemplateTail.Tests.misspelt
#print axioms JsProof.Test262.TemplateTail.Tests.overwritten
#print axioms JsProof.Test262.TemplateTail.Tests.noDecrease
#print axioms JsProof.Test262.TemplateTail.Tests.two
#print axioms JsProof.Test262.TemplateTail.Tests.budget
