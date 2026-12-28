import Test262EvalScopes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalScopes.Tests

open FunctionAccess (Mode)

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false

def inside (call : String) :=
  "var __1='G';function testcase(){var o=new Object();o.__1='object';var _eval=eval;" ++
  "var __1='F';with(o){assert(" ++ call ++ ",'alias');}}testcase();"

theorem withAlias :
    accepts .sloppy (inside "_eval(\"'G'===__1\")") = true := by kernel_rfl

def nestedUse (expect : String) :=
  "var __3='G';function testcase(){var __3='outer';var r=eval(\"var __3='inner';eval(\\\"'" ++
  expect ++ "'===__3\\\")\");assert(r);}testcase();"

theorem nestedDirect :
    accepts .both (nestedUse "inner") = true := by kernel_rfl

theorem shadowedAlias :
    accepts .sloppy (inside "_eval(\"'object'===__1\")") = false := by kernel_rfl

theorem strictWith :
    accepts .strict (inside "_eval(\"'G'===__1\")") = false := by kernel_rfl

theorem missingOuter :
    accepts .both (nestedUse "outer") = false := by kernel_rfl

theorem catchWrite :
    accepts .both "var __1='G';function testcase(){var __1='F';try{throw 'error';}catch(e){var __1='C';assert(eval(\"'C'===__1\"),'catch');}}testcase();" =
      true := by kernel_rfl

theorem calledChild :
    accepts .both "var __1='G';function testcase(){var __1='F';function foo(){var __1='C';assert(eval(\"'C'===__1\"),'child');}foo();}testcase();" = true := by kernel_rfl

theorem lexicalGlobals :
    accepts .both "var actualStrict;var actualNonStrict;let x='A';{let x='B';actualNonStrict=(0,eval)('x;');actualStrict=(0,eval)('\"use strict\";x;');}assert.sameValue(actualNonStrict,'A','first');assert.sameValue(actualStrict,'A','second');" = true := by kernel_rfl

theorem escapedAlias :
    accepts .both "var __1='A';function testcase(){var _eval=eval; var __1='B';assert(_eval(\"'B'===__1\"),'wrong');}testcase();" = false := by kernel_rfl

theorem wrongReceiver :
    accepts .both "var thisValue;(function(){thisValue=(0,eval)('this;');}());assert.sameValue(thisValue,undefined);" =
      false := by kernel_rfl

theorem callerReceiver :
    accepts .strict "var thisValue;(function(){thisValue=eval('this;');}());assert.sameValue(thisValue,undefined);" =
      true := by kernel_rfl

theorem ownDirective :
    accepts .sloppy "var thisValue;(function(){thisValue=eval('\"use strict\";this;');}());assert.sameValue(thisValue,this);" = true := by kernel_rfl

theorem sideEffect :
    accepts .both "assert.sameValue(eval('this; this;'),this);" = false := by kernel_rfl

theorem outerTail :
    accepts .both "assert.sameValue(eval('this;'),this); throw 1;" = false := by kernel_rfl

theorem invalidSpelling :
    accepts .both "var eval='a';function testcase(){var eval='b';assert(eval(\"'b'===eval\"),'bad');}testcase();" = false := by kernel_rfl

end JsProof.Test262.EvalScopes.Tests

#print axioms JsProof.Test262.EvalScopes.Record
#print axioms JsProof.Test262.EvalScopes.Chain
#print axioms JsProof.Test262.EvalScopes.globalThis
#print axioms JsProof.Test262.EvalScopes.withObject
#print axioms JsProof.Test262.EvalScopes.evaluator
#print axioms JsProof.Test262.EvalScopes.assertion
#print axioms JsProof.Test262.EvalScopes.testcase
#print axioms JsProof.Test262.EvalScopes.global
#print axioms JsProof.Test262.EvalScopes.withScope
#print axioms JsProof.Test262.EvalScopes.Binding
#print axioms JsProof.Test262.EvalScopes.Memory
#print axioms JsProof.Test262.EvalScopes.Store
#print axioms JsProof.Test262.EvalScopes.findCell
#print axioms JsProof.Test262.EvalScopes.setCell
#print axioms JsProof.Test262.EvalScopes.read_after
#print axioms JsProof.Test262.EvalScopes.untouched
#print axioms JsProof.Test262.EvalScopes.context
#print axioms JsProof.Test262.EvalScopes.State
#print axioms JsProof.Test262.EvalScopes.State.enter
#print axioms JsProof.Test262.EvalScopes.State.bind
#print axioms JsProof.Test262.EvalScopes.State.frame
#print axioms JsProof.Test262.EvalScopes.implicitThis
#print axioms JsProof.Test262.EvalScopes.State.call
#print axioms JsProof.Test262.EvalScopes.direct
#print axioms JsProof.Test262.EvalScopes.indirect
#print axioms JsProof.Test262.EvalScopes.lookupValue
#print axioms JsProof.Test262.EvalScopes.Resolved
#print axioms JsProof.Test262.EvalScopes.lookupValue_iff
#print axioms JsProof.Test262.EvalScopes.variableSlot
#print axioms JsProof.Test262.EvalScopes.initial
#print axioms JsProof.Test262.EvalScopes.State.slot
#print axioms JsProof.Test262.EvalScopes.State.update
#print axioms JsProof.Test262.EvalScopes.Route
#print axioms JsProof.Test262.EvalScopes.Route.directCall
#print axioms JsProof.Test262.EvalScopes.Route.binding
#print axioms JsProof.Test262.EvalScopes.Route.site
#print axioms JsProof.Test262.EvalScopes.letters
#print axioms JsProof.Test262.EvalScopes.Query
#print axioms JsProof.Test262.EvalScopes.expression
#print axioms JsProof.Test262.EvalScopes.decode
#print axioms JsProof.Test262.EvalScopes.Recovered
#print axioms JsProof.Test262.EvalScopes.decoded
#print axioms JsProof.Test262.EvalScopes.load
#print axioms JsProof.Test262.EvalScopes.Loaded
#print axioms JsProof.Test262.EvalScopes.load_iff
#print axioms JsProof.Test262.EvalScopes.eval
#print axioms JsProof.Test262.EvalScopes.evaluate
#print axioms JsProof.Test262.EvalScopes.engine
#print axioms JsProof.Test262.EvalScopes.invoke
#print axioms JsProof.Test262.EvalScopes.Applied
#print axioms JsProof.Test262.EvalScopes.invoke_iff
#print axioms JsProof.Test262.EvalScopes.Applied.restored
#print axioms JsProof.Test262.EvalScopes.receiver
#print axioms JsProof.Test262.EvalScopes.SiteKind
#print axioms JsProof.Test262.EvalScopes.Source
#print axioms JsProof.Test262.EvalScopes.Source.route
#print axioms JsProof.Test262.EvalScopes.LabelTest
#print axioms JsProof.Test262.EvalScopes.literal
#print axioms JsProof.Test262.EvalScopes.labelled
#print axioms JsProof.Test262.EvalScopes.bound
#print axioms JsProof.Test262.EvalScopes.bound_iff
#print axioms JsProof.Test262.EvalScopes.alias
#print axioms JsProof.Test262.EvalScopes.routine
#print axioms JsProof.Test262.EvalScopes.enterCatch
#print axioms JsProof.Test262.EvalScopes.caught
#print axioms JsProof.Test262.EvalScopes.lexical
#print axioms JsProof.Test262.EvalScopes.assertAvailable
#print axioms JsProof.Test262.EvalScopes.assertEval
#print axioms JsProof.Test262.EvalScopes.assertEval_iff
#print axioms JsProof.Test262.EvalScopes.Nested
#print axioms JsProof.Test262.EvalScopes.Read.optionalAlias
#print axioms JsProof.Test262.EvalScopes.Read.source
#print axioms JsProof.Test262.EvalScopes.Read.labelledVar
#print axioms JsProof.Test262.EvalScopes.Read.nested
#print axioms JsProof.Test262.EvalScopes.inner
#print axioms JsProof.Test262.EvalScopes.varOwner
#print axioms JsProof.Test262.EvalScopes.instantiate
#print axioms JsProof.Test262.EvalScopes.instantiate_exact
#print axioms JsProof.Test262.EvalScopes.closeEval
#print axioms JsProof.Test262.EvalScopes.nested
#print axioms JsProof.Test262.EvalScopes.NestedRun
#print axioms JsProof.Test262.EvalScopes.nested_iff
#print axioms JsProof.Test262.EvalScopes.exercise
#print axioms JsProof.Test262.EvalScopes.lookupRun
#print axioms JsProof.Test262.EvalScopes.LookupChecked
#print axioms JsProof.Test262.EvalScopes.lookup_iff
#print axioms JsProof.Test262.EvalScopes.Call
#print axioms JsProof.Test262.EvalScopes.Call.route
#print axioms JsProof.Test262.EvalScopes.Call.typed
#print axioms JsProof.Test262.EvalScopes.checkKind
#print axioms JsProof.Test262.EvalScopes.kind_iff
#print axioms JsProof.Test262.EvalScopes.ThisCase
#print axioms JsProof.Test262.EvalScopes.ThisCase.expected
#print axioms JsProof.Test262.EvalScopes.ThisCase.initial
#print axioms JsProof.Test262.EvalScopes.ThisCase.entry
#print axioms JsProof.Test262.EvalScopes.ThisCase.restore
#print axioms JsProof.Test262.EvalScopes.ThisCase.slot
#print axioms JsProof.Test262.EvalScopes.thisRun
#print axioms JsProof.Test262.EvalScopes.ThisChecked
#print axioms JsProof.Test262.EvalScopes.this_iff
#print axioms JsProof.Test262.EvalScopes.ThisChecked.value
#print axioms JsProof.Test262.EvalScopes.Heritage
#print axioms JsProof.Test262.EvalScopes.Heritage.environment
#print axioms JsProof.Test262.EvalScopes.Heritage.owner
#print axioms JsProof.Test262.EvalScopes.Heritage.answer
#print axioms JsProof.Test262.EvalScopes.chosen
#print axioms JsProof.Test262.EvalScopes.preserved
#print axioms JsProof.Test262.EvalScopes.identified
#print axioms JsProof.Test262.EvalScopes.identified_iff
#print axioms JsProof.Test262.EvalScopes.output
#print axioms JsProof.Test262.EvalScopes.Wrote
#print axioms JsProof.Test262.EvalScopes.output_iff
#print axioms JsProof.Test262.EvalScopes.restoreGlobal
#print axioms JsProof.Test262.EvalScopes.heritage
#print axioms JsProof.Test262.EvalScopes.Inherited
#print axioms JsProof.Test262.EvalScopes.heritage_iff
#print axioms JsProof.Test262.EvalScopes.Read.extraObject
#print axioms JsProof.Test262.EvalScopes.Read.check
#print axioms JsProof.Test262.EvalScopes.Read.localVar
#print axioms JsProof.Test262.EvalScopes.Read.checked
#print axioms JsProof.Test262.EvalScopes.Read.withBody
#print axioms JsProof.Test262.EvalScopes.Read.child
#print axioms JsProof.Test262.EvalScopes.Read.catcher
#print axioms JsProof.Test262.EvalScopes.Read.nestedBody
#print axioms JsProof.Test262.EvalScopes.Read.lookup
#print axioms JsProof.Test262.EvalScopes.Read.call
#print axioms JsProof.Test262.EvalScopes.Read.same
#print axioms JsProof.Test262.EvalScopes.Read.globalReceiver
#print axioms JsProof.Test262.EvalScopes.Read.functionReceiver
#print axioms JsProof.Test262.EvalScopes.Read.expect
#print axioms JsProof.Test262.EvalScopes.Read.heritage
#print axioms JsProof.Test262.EvalScopes.Script
#print axioms JsProof.Test262.EvalScopes.Program
#print axioms JsProof.Test262.EvalScopes.lex
#print axioms JsProof.Test262.EvalScopes.Read.grammar
#print axioms JsProof.Test262.EvalScopes.Read.required
#print axioms JsProof.Test262.EvalScopes.Read.sameMode
#print axioms JsProof.Test262.EvalScopes.Read.sameMode_iff
#print axioms JsProof.Test262.EvalScopes.read
#print axioms JsProof.Test262.EvalScopes.read_iff
#print axioms JsProof.Test262.EvalScopes.execute
#print axioms JsProof.Test262.EvalScopes.Effects
#print axioms JsProof.Test262.EvalScopes.execute_iff
#print axioms JsProof.Test262.EvalScopes.Observed
#print axioms JsProof.Test262.EvalScopes.works
#print axioms JsProof.Test262.EvalScopes.works_iff
#print axioms JsProof.Test262.EvalScopes.check
#print axioms JsProof.Test262.EvalScopes.check_iff
#print axioms JsProof.Test262.EvalScopes.Pass
#print axioms JsProof.Test262.EvalScopes.pass
#print axioms JsProof.Test262.EvalScopes.pass_both
#print axioms JsProof.Test262.EvalScopes.replay
#print axioms JsProof.Test262.EvalScopes.Pass.effects
#print axioms JsProof.Test262.EvalScopes.Tests.withAlias
#print axioms JsProof.Test262.EvalScopes.Tests.nestedDirect
#print axioms JsProof.Test262.EvalScopes.Tests.shadowedAlias
#print axioms JsProof.Test262.EvalScopes.Tests.strictWith
#print axioms JsProof.Test262.EvalScopes.Tests.missingOuter
#print axioms JsProof.Test262.EvalScopes.Tests.catchWrite
#print axioms JsProof.Test262.EvalScopes.Tests.calledChild
#print axioms JsProof.Test262.EvalScopes.Tests.lexicalGlobals
#print axioms JsProof.Test262.EvalScopes.Tests.escapedAlias
#print axioms JsProof.Test262.EvalScopes.Tests.wrongReceiver
#print axioms JsProof.Test262.EvalScopes.Tests.callerReceiver
#print axioms JsProof.Test262.EvalScopes.Tests.ownDirective
#print axioms JsProof.Test262.EvalScopes.Tests.sideEffect
#print axioms JsProof.Test262.EvalScopes.Tests.outerTail
#print axioms JsProof.Test262.EvalScopes.Tests.invalidSpelling
