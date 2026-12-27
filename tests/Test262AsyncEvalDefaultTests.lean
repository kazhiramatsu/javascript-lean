import Test262AsyncEvalDefault
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncEvalDefault.Tests


def acceptsText (promise : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse promise ts with
    | some p => check promise p
    | none => false
  | _ => false

def delayed (name gap : String) :=
  "var callCount=0;var f=async function f(x,y=eval('var " ++ name ++
  " = 7'),z){callCount=callCount+1;}" ++ gap ++
  "f().then(_=>{throw new Test262Error('function should not be resolved');}," ++
  "error=>assert.sameValue(error.constructor,SyntaxError))" ++
  ".then(()=>{assert.sameValue(callCount,0,'function body is not evaluated');},$DONE)" ++
  ".then($DONE,$DONE);"

def syncClient (text : String) :=
  "var callCount=0;var f;f=async function* g(arg=eval('" ++ text ++
  "')){callCount=callCount+1;};assert.throws(SyntaxError,function(){f();});" ++
  "assert.sameValue(callCount,0,'generator function body not evaluated');"

theorem laterName : acceptsText true (delayed "z" "/*\n*/") = true := by kernel_rfl

theorem freshName : acceptsText true (delayed "other" "\n") = false := by kernel_rfl

theorem syncGenerator : acceptsText false (syncClient "var arg = 9") = true := by kernel_rfl

theorem malformed : acceptsText false (syncClient "var arg = ") = false := by kernel_rfl

theorem beforeName : acceptsText true (delayed "x" ";") = true := by kernel_rfl

theorem ownName : acceptsText true (delayed "y" "\n") = true := by kernel_rfl

theorem missingTerminator : acceptsText true (delayed "x" "") = false := by kernel_rfl

theorem duplicateStatements :
    acceptsText false (syncClient "var arg = 9;var arg = 10") = false := by kernel_rfl

theorem explicitTerminator :
    acceptsText false (syncClient "var arg = 1;") = true := by kernel_rfl

theorem alias :
    acceptsText false (syncClient "var callCount = 0") = false := by kernel_rfl

theorem wrongMonitor : acceptsText true (syncClient "var arg") = false := by kernel_rfl

theorem wrongMode : acceptsText false (delayed "x" ";") = false := by kernel_rfl

theorem strictRefused :
    acceptsText false ("'use strict';" ++ syncClient "var arg") = false := by kernel_rfl

def arrows (args : String) :=
  "var callCount=0;var f;f=(" ++ args ++ ")=>{callCount=callCount+1;};" ++
  "assert.throws(SyntaxError,function(){f();});" ++
  "assert.sameValue(callCount,0,'arrow function body not evaluated');"

theorem arrowDefault : acceptsText false (arrows "q=eval('var q')") = true := by kernel_rfl

theorem hidden : acceptsText false (arrows "eval,q=eval('var q')") = false := by kernel_rfl

theorem duplicateFormal : acceptsText false (arrows "q,q=eval('var q')") =
    false := by kernel_rfl

theorem doubleReport : ((driver ⟨true,false,true,true⟩).run 3).map
    (fun t => t.data.reports) = some [.testError 0,undef] := by kernel_rfl

theorem countRejected : ((driver ⟨true,true,true,false⟩).run 3).map
    (fun t => t.data.reports) = some [.testError 2] := by kernel_rfl


end JsProof.Test262.AsyncEvalDefault.Tests

#print axioms JsProof.Test262.AsyncEvalDefault.Tokens
#print axioms JsProof.Test262.AsyncEvalDefault.Declaration
#print axioms JsProof.Test262.AsyncEvalDefault.terminator
#print axioms JsProof.Test262.AsyncEvalDefault.terminate
#print axioms JsProof.Test262.AsyncEvalDefault.admissible
#print axioms JsProof.Test262.AsyncEvalDefault.inner
#print axioms JsProof.Test262.AsyncEvalDefault.Parsed
#print axioms JsProof.Test262.AsyncEvalDefault.parsed
#print axioms JsProof.Test262.AsyncEvalDefault.Parsed.distinct
#print axioms JsProof.Test262.AsyncEvalDefault.Form
#print axioms JsProof.Test262.AsyncEvalDefault.Callable
#print axioms JsProof.Test262.AsyncEvalDefault.Callable.promise
#print axioms JsProof.Test262.AsyncEvalDefault.Callable.names
#print axioms JsProof.Test262.AsyncEvalDefault.fillSlots
#print axioms JsProof.Test262.AsyncEvalDefault.Callable.initial
#print axioms JsProof.Test262.AsyncEvalDefault.Callable.frame
#print axioms JsProof.Test262.AsyncEvalDefault.Callable.interval
#print axioms JsProof.Test262.AsyncEvalDefault.place
#print axioms JsProof.Test262.AsyncEvalDefault.names_stable
#print axioms JsProof.Test262.AsyncEvalDefault.present_iff
#print axioms JsProof.Test262.AsyncEvalDefault.clash_iff
#print axioms JsProof.Test262.AsyncEvalDefault.error_iff
#print axioms JsProof.Test262.AsyncEvalDefault.current_collision
#print axioms JsProof.Test262.AsyncEvalDefault.later_collision
#print axioms JsProof.Test262.AsyncEvalDefault.earlier_collision
#print axioms JsProof.Test262.AsyncEvalDefault.immediate_ordinary
#print axioms JsProof.Test262.AsyncEvalDefault.immediate_generator
#print axioms JsProof.Test262.AsyncEvalDefault.strict_isolated
#print axioms JsProof.Test262.AsyncEvalDefault.lookup_reserved
#print axioms JsProof.Test262.AsyncEvalDefault.unrelated
#print axioms JsProof.Test262.AsyncEvalDefault.unchanged
#print axioms JsProof.Test262.AsyncEvalDefault.disjoint
#print axioms JsProof.Test262.AsyncEvalDefault.reserved_before_eval
#print axioms JsProof.Test262.AsyncEvalDefault.Program
#print axioms JsProof.Test262.AsyncEvalDefault.valid
#print axioms JsProof.Test262.AsyncEvalDefault.Exit
#print axioms JsProof.Test262.AsyncEvalDefault.Effect
#print axioms JsProof.Test262.AsyncEvalDefault.early
#print axioms JsProof.Test262.AsyncEvalDefault.continueCall
#print axioms JsProof.Test262.AsyncEvalDefault.invoke
#print axioms JsProof.Test262.AsyncEvalDefault.early_iff
#print axioms JsProof.Test262.AsyncEvalDefault.skip_initializer
#print axioms JsProof.Test262.AsyncEvalDefault.fresh_call
#print axioms JsProof.Test262.AsyncEvalDefault.generator_no_iterator
#print axioms JsProof.Test262.AsyncEvalDefault.Client
#print axioms JsProof.Test262.AsyncEvalDefault.client
#print axioms JsProof.Test262.AsyncEvalDefault.Client.Correct
#print axioms JsProof.Test262.AsyncEvalDefault.correct_iff
#print axioms JsProof.Test262.AsyncEvalDefault.Task
#print axioms JsProof.Test262.AsyncEvalDefault.Probe
#print axioms JsProof.Test262.AsyncEvalDefault.State
#print axioms JsProof.Test262.AsyncEvalDefault.Job
#print axioms JsProof.Test262.AsyncEvalDefault.Ops
#print axioms JsProof.Test262.AsyncEvalDefault.Batch
#print axioms JsProof.Test262.AsyncEvalDefault.Driver
#print axioms JsProof.Test262.AsyncEvalDefault.World
#print axioms JsProof.Test262.AsyncEvalDefault.undef
#print axioms JsProof.Test262.AsyncEvalDefault.ok
#print axioms JsProof.Test262.AsyncEvalDefault.syntaxObject
#print axioms JsProof.Test262.AsyncEvalDefault.failure
#print axioms JsProof.Test262.AsyncEvalDefault.launch
#print axioms JsProof.Test262.AsyncEvalDefault.dispatch
#print axioms JsProof.Test262.AsyncEvalDefault.handle
#print axioms JsProof.Test262.AsyncEvalDefault.success
#print axioms JsProof.Test262.AsyncEvalDefault.driver
#print axioms JsProof.Test262.AsyncEvalDefault.jobs
#print axioms JsProof.Test262.AsyncEvalDefault.finalData
#print axioms JsProof.Test262.AsyncEvalDefault.total
#print axioms JsProof.Test262.AsyncEvalDefault.accepted_iff
#print axioms JsProof.Test262.AsyncEvalDefault.passes_iff
#print axioms JsProof.Test262.AsyncEvalDefault.checked_iff
#print axioms JsProof.Test262.AsyncEvalDefault.check
#print axioms JsProof.Test262.AsyncEvalDefault.Verified
#print axioms JsProof.Test262.AsyncEvalDefault.check_iff
#print axioms JsProof.Test262.AsyncEvalDefault.never_parser_failure
#print axioms JsProof.Test262.AsyncEvalDefault.conditions
#print axioms JsProof.Test262.AsyncEvalDefault.Verified.unique
#print axioms JsProof.Test262.AsyncEvalDefault.Verified.default_uninitialized
#print axioms JsProof.Test262.AsyncEvalDefault.Verified.blocked
#print axioms JsProof.Test262.AsyncEvalDefault.observer
#print axioms JsProof.Test262.AsyncEvalDefault.lexAll
#print axioms JsProof.Test262.AsyncEvalDefault.Wrapper
#print axioms JsProof.Test262.AsyncEvalDefault.wrapper
#print axioms JsProof.Test262.AsyncEvalDefault.star
#print axioms JsProof.Test262.AsyncEvalDefault.head
#print axioms JsProof.Test262.AsyncEvalDefault.later
#print axioms JsProof.Test262.AsyncEvalDefault.parameters
#print axioms JsProof.Test262.AsyncEvalDefault.close
#print axioms JsProof.Test262.AsyncEvalDefault.callable
#print axioms JsProof.Test262.AsyncEvalDefault.target
#print axioms JsProof.Test262.AsyncEvalDefault.expected
#print axioms JsProof.Test262.AsyncEvalDefault.label
#print axioms JsProof.Test262.AsyncEvalDefault.count
#print axioms JsProof.Test262.AsyncEvalDefault.immediate
#print axioms JsProof.Test262.AsyncEvalDefault.arrow
#print axioms JsProof.Test262.AsyncEvalDefault.thenCall
#print axioms JsProof.Test262.AsyncEvalDefault.reactions
#print axioms JsProof.Test262.AsyncEvalDefault.parse
#print axioms JsProof.Test262.AsyncEvalDefault.Pass
#print axioms JsProof.Test262.AsyncEvalDefault.pass
#print axioms JsProof.Test262.AsyncEvalDefault.Pass.replay
#print axioms JsProof.Test262.AsyncEvalDefault.Pass.conflict
#print axioms JsProof.Test262.AsyncEvalDefault.Pass.execution
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.laterName
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.freshName
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.syncGenerator
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.malformed
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.beforeName
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.ownName
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.missingTerminator
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.duplicateStatements
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.explicitTerminator
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.alias
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.wrongMonitor
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.wrongMode
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.strictRefused
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.arrowDefault
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.hidden
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.duplicateFormal
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.doubleReport
#print axioms JsProof.Test262.AsyncEvalDefault.Tests.countRejected
