import Test262WithCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WithCapture.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


def captureSite (evalSource : String) :=
  "var x=5;var objectRecord={x:8};var probeBefore=function(){return x;};" ++
    "var probeExpr,probeBody;with(eval('" ++ evalSource ++ "')," ++
    "probeExpr=function(){return x;},objectRecord)var x=6,_=probeBody=function(){return x;};" ++
    "assert.sameValue(probeBefore(),7,'reference preceding statement');" ++
    "assert.sameValue(probeExpr(),7,'reference from expression');" ++
    "assert.sameValue(probeBody(),6,'reference from statement body');"

theorem dynamic : accepted .eval (captureSite "var x=7;") = true := by kernel_rfl

def fromParent (input : String) :=
  "function f(o){var x=37;function innerf(o){with(o){return x;}}return innerf(o);}" ++
    "assert.sameValue(f({})," ++ input ++ ");"

theorem outer_local : accepted .script (fromParent "37") = true := by kernel_rfl

theorem wrong_scope : accepted .script (fromParent "17") = false := by kernel_rfl
theorem no_authorization : accepted .script (captureSite "var x=7;") = false := by kernel_rfl
theorem other_binding : accepted .eval (captureSite "var y=7;") = false := by kernel_rfl
theorem different_eval : accepted .eval (captureSite "var x=8;") = false := by kernel_rfl
theorem no_extra_eval : accepted .eval (captureSite "var x=7;x=2;") = false := by kernel_rfl

def recreate (n : String) :=
  "var obj={test262id:4};with(obj){var test262id=delete obj.test262id;}" ++
  "assert.sameValue(obj.test262id,true);assert.sameValue(test262id," ++ n ++ ");"

theorem saved_reference : accepted .script (recreate "undefined") = true := by kernel_rfl
theorem no_retargeting : accepted .script (recreate "true") = false := by kernel_rfl
theorem no_trailing_input : accepted .script (recreate "true" ++ "f();") = false := by kernel_rfl

def getProp (line : String) :=
  "var o={prop:'a'};var f;with(o){f=function(){return" ++ line ++
    "prop;}}o.prop='b';assert.sameValue(f(),'b','f()');"

theorem read_later : accepted .script (getProp " ") = true := by kernel_rfl
theorem not_after_asi : accepted .script (getProp "\n") = false := by kernel_rfl

def wrapper (v : String) :=
  "var o=" ++ v ++ ";var foo=0;with(o){foo=18;}assert.sameValue(foo,18);"

theorem string_wrapper : accepted .script (wrapper "'a'") = true := by kernel_rfl
theorem no_wrapper : accepted .script (wrapper "null") = false := by kernel_rfl

def abruptGuard (expected : String) :=
  "var a=1;var o={a:2};try{with(o){a=3;throw 2;a=9;}}catch(e){}" ++
  "assert.sameValue(a,1,'a');assert.sameValue(o.a," ++ expected ++ ",'o.a');"

theorem throw_skips : accepted .script (abruptGuard "3") = true := by kernel_rfl
theorem throw_no_late_write : accepted .script (abruptGuard "9") = false := by kernel_rfl

theorem wrong_ascription : (read .eval []) = none := by kernel_rfl

end JsProof.Test262.WithCapture.Tests

#print axioms JsProof.Test262.WithCapture.Record
#print axioms JsProof.Test262.WithCapture.Chain
#print axioms JsProof.Test262.WithCapture.V
#print axioms JsProof.Test262.WithCapture.Closure
#print axioms JsProof.Test262.WithCapture.Memory
#print axioms JsProof.Test262.WithCapture.Store
#print axioms JsProof.Test262.WithCapture.State
#print axioms JsProof.Test262.WithCapture.Action
#print axioms JsProof.Test262.WithCapture.data
#print axioms JsProof.Test262.WithCapture.variableSlot
#print axioms JsProof.Test262.WithCapture.make
#print axioms JsProof.Test262.WithCapture.ctx
#print axioms JsProof.Test262.WithCapture.badObject
#print axioms JsProof.Test262.WithCapture.referenceError
#print axioms JsProof.Test262.WithCapture.remember
#print axioms JsProof.Test262.WithCapture.operations
#print axioms JsProof.Test262.WithCapture.under
#print axioms JsProof.Test262.WithCapture.restored
#print axioms JsProof.Test262.WithCapture.under_object
#print axioms JsProof.Test262.WithCapture.nullish
#print axioms JsProof.Test262.WithCapture.load
#print axioms JsProof.Test262.WithCapture.assign
#print axioms JsProof.Test262.WithCapture.constant
#print axioms JsProof.Test262.WithCapture.write
#print axioms JsProof.Test262.WithCapture.normal
#print axioms JsProof.Test262.WithCapture.normal_iff
#print axioms JsProof.Test262.WithCapture.returning
#print axioms JsProof.Test262.WithCapture.returned
#print axioms JsProof.Test262.WithCapture.capture
#print axioms JsProof.Test262.WithCapture.find
#print axioms JsProof.Test262.WithCapture.saved
#print axioms JsProof.Test262.WithCapture.Closure.run
#print axioms JsProof.Test262.WithCapture.invoked
#print axioms JsProof.Test262.WithCapture.call
#print axioms JsProof.Test262.WithCapture.close
#print axioms JsProof.Test262.WithCapture.live_cell
#print axioms JsProof.Test262.WithCapture.Placement
#print axioms JsProof.Test262.WithCapture.Placement.owner
#print axioms JsProof.Test262.WithCapture.activation
#print axioms JsProof.Test262.WithCapture.nested
#print axioms JsProof.Test262.WithCapture.from_activation
#print axioms JsProof.Test262.WithCapture.removeLink
#print axioms JsProof.Test262.WithCapture.objectState
#print axioms JsProof.Test262.WithCapture.deletedState
#print axioms JsProof.Test262.WithCapture.reassign
#print axioms JsProof.Test262.WithCapture.deleted
#print axioms JsProof.Test262.WithCapture.same_reference
#print axioms JsProof.Test262.WithCapture.reassign_after_delete
#print axioms JsProof.Test262.WithCapture.strict_deleted
#print axioms JsProof.Test262.WithCapture.changes
#print axioms JsProof.Test262.WithCapture.throwAfter
#print axioms JsProof.Test262.WithCapture.interrupted
#print axioms JsProof.Test262.WithCapture.caught
#print axioms JsProof.Test262.WithCapture.effects_survive
#print axioms JsProof.Test262.WithCapture.missing
#print axioms JsProof.Test262.WithCapture.ensure
#print axioms JsProof.Test262.WithCapture.mustThrow
#print axioms JsProof.Test262.WithCapture.skips
#print axioms JsProof.Test262.WithCapture.assigned
#print axioms JsProof.Test262.WithCapture.outside
#print axioms JsProof.Test262.WithCapture.no_leak
#print axioms JsProof.Test262.WithCapture.absent
#print axioms JsProof.Test262.WithCapture.success
#print axioms JsProof.Test262.WithCapture.nullish_bypass
#print axioms JsProof.Test262.WithCapture.boxed
#print axioms JsProof.Test262.WithCapture.before
#print axioms JsProof.Test262.WithCapture.inside
#print axioms JsProof.Test262.WithCapture.global_after
#print axioms JsProof.Test262.WithCapture.property_after
#print axioms JsProof.Test262.WithCapture.nestedAssignment
#print axioms JsProof.Test262.WithCapture.body
#print axioms JsProof.Test262.WithCapture.closes
#print axioms JsProof.Test262.WithCapture.closed
#print axioms JsProof.Test262.WithCapture.openStart
#print axioms JsProof.Test262.WithCapture.opens
#print axioms JsProof.Test262.WithCapture.opened
#print axioms JsProof.Test262.WithCapture.Plan
#print axioms JsProof.Test262.WithCapture.Mode
#print axioms JsProof.Test262.WithCapture.Program
#print axioms JsProof.Test262.WithCapture.family
#print axioms JsProof.Test262.WithCapture.property
#print axioms JsProof.Test262.WithCapture.run
#print axioms JsProof.Test262.WithCapture.check
#print axioms JsProof.Test262.WithCapture.Observed
#print axioms JsProof.Test262.WithCapture.check_iff
#print axioms JsProof.Test262.WithCapture.close_observes
#print axioms JsProof.Test262.WithCapture.open_observes
#print axioms JsProof.Test262.WithCapture.abrupt_observes
#print axioms JsProof.Test262.WithCapture.delete_observes
#print axioms JsProof.Test262.WithCapture.Reader
#print axioms JsProof.Test262.WithCapture.literal
#print axioms JsProof.Test262.WithCapture.assertion
#print axioms JsProof.Test262.WithCapture.bind
#print axioms JsProof.Test262.WithCapture.getClosure
#print axioms JsProof.Test262.WithCapture.brace
#print axioms JsProof.Test262.WithCapture.getter
#print axioms JsProof.Test262.WithCapture.returnCall
#print axioms JsProof.Test262.WithCapture.readArgument
#print axioms JsProof.Test262.WithCapture.deletion
#print axioms JsProof.Test262.WithCapture.boxRead
#print axioms JsProof.Test262.WithCapture.invalid
#print axioms JsProof.Test262.WithCapture.objectField
#print axioms JsProof.Test262.WithCapture.shadow
#print axioms JsProof.Test262.WithCapture.abrupt
#print axioms JsProof.Test262.WithCapture.fAssertion
#print axioms JsProof.Test262.WithCapture.readBefore
#print axioms JsProof.Test262.WithCapture.readInside
#print axioms JsProof.Test262.WithCapture.headAndBody
#print axioms JsProof.Test262.WithCapture.probe
#print axioms JsProof.Test262.WithCapture.endProbe
#print axioms JsProof.Test262.WithCapture.readClose
#print axioms JsProof.Test262.WithCapture.evaluated
#print axioms JsProof.Test262.WithCapture.eval_read
#print axioms JsProof.Test262.WithCapture.readOpen
#print axioms JsProof.Test262.WithCapture.lex
#print axioms JsProof.Test262.WithCapture.ordinary
#print axioms JsProof.Test262.WithCapture.read
#print axioms JsProof.Test262.WithCapture.selected
#print axioms JsProof.Test262.WithCapture.Pass
#print axioms JsProof.Test262.WithCapture.pass_sloppy
#print axioms JsProof.Test262.WithCapture.replay
#print axioms JsProof.Test262.WithCapture.no_strict
#print axioms JsProof.Test262.WithCapture.Tests.dynamic
#print axioms JsProof.Test262.WithCapture.Tests.outer_local
#print axioms JsProof.Test262.WithCapture.Tests.wrong_scope
#print axioms JsProof.Test262.WithCapture.Tests.no_authorization
#print axioms JsProof.Test262.WithCapture.Tests.other_binding
#print axioms JsProof.Test262.WithCapture.Tests.different_eval
#print axioms JsProof.Test262.WithCapture.Tests.no_extra_eval
#print axioms JsProof.Test262.WithCapture.Tests.saved_reference
#print axioms JsProof.Test262.WithCapture.Tests.no_retargeting
#print axioms JsProof.Test262.WithCapture.Tests.no_trailing_input
#print axioms JsProof.Test262.WithCapture.Tests.read_later
#print axioms JsProof.Test262.WithCapture.Tests.not_after_asi
#print axioms JsProof.Test262.WithCapture.Tests.string_wrapper
#print axioms JsProof.Test262.WithCapture.Tests.no_wrapper
#print axioms JsProof.Test262.WithCapture.Tests.throw_skips
#print axioms JsProof.Test262.WithCapture.Tests.throw_no_late_write
#print axioms JsProof.Test262.WithCapture.Tests.wrong_ascription
