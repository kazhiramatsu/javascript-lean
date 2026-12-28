import Test262FunctionAccess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.FunctionAccess.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false

def dynamicCaller (directive : String) :=
  "var foo=new Function(\"" ++ directive ++
    "for(var tempIndex in this){assert.notSameValue(tempIndex,'caller');}\");" ++
    "foo.call(foo);"

def bindExample :=
  "function target(){}var self={};var bound=target.bind(self);" ++
    "assert.sameValue(bound.hasOwnProperty('caller'),false);" ++
    "assert.sameValue(bound.hasOwnProperty('arguments'),false);" ++
    "assert.throws(TypeError,function(){return bound.caller;});" ++
    "assert.throws(TypeError,function(){bound.caller={};});" ++
    "assert.throws(TypeError,function(){return bound.arguments;});" ++
    "assert.throws(TypeError,function(){bound.arguments={};});"

theorem nested : accepted .both (dynamicCaller "'use strict';") = true := by kernel_rfl
theorem wrapper : accepted .sloppy bindExample = true := by kernel_rfl
theorem no_directive : accepted .sloppy (dynamicCaller "") = false := by kernel_rfl
theorem escaped : accepted .sloppy (dynamicCaller "'use\\x20strict';") = false := by kernel_rfl
theorem escaped_top : accepted .sloppy
    "function foo(){'use\\x20strict';}assert.throws(TypeError,function(){var temp=foo.caller;});" =
    false := by kernel_rfl
theorem extra_inner : accepted .both (dynamicCaller "'use strict';foo();") = false := by kernel_rfl
theorem extra_outer : accepted .both (bindExample ++ "self();") = false := by kernel_rfl
theorem instanceData : accepted .both
    "var foo=function(){this.arguments=9;}\nvar obj=new foo();assert.sameValue(obj.arguments,9);" =
    true := by kernel_rfl
theorem wrongValue : accepted .both
    "var foo=function(){this.caller=7;};var obj=new foo();assert.sameValue(obj.caller,8);" =
    false := by kernel_rfl
theorem wrongReceiver : accepted .both
    "var foo=function(){this.caller=7;};var obj=new foo();assert.sameValue(foo.caller,7);" =
    false := by kernel_rfl
theorem readStrict : accepted .strict
    "assert.throws(TypeError,function(){var foo=function(){}\nvar temp=foo.caller;});" =
    true := by kernel_rfl
theorem invalidStrict : accepted .both
    "assert.throws(TypeError,function(){var foo=function(){}\nvar temp=foo.caller;});" =
    false := by kernel_rfl
theorem ownStrict : accepted .strict
    "(function(){}).hasOwnProperty('arguments');" = true := by kernel_rfl
theorem descriptorStrict : accepted .strict
    "Object.getOwnPropertyDescriptor(function(){},'caller');" = true := by kernel_rfl
theorem inheritedStrict : accepted .strict
    "'arguments' in function(){};" = true := by kernel_rfl
theorem modeMismatch : accepted .sloppy
    "'caller' in function(){};" = false := by kernel_rfl
theorem forbiddenReceiver :
    execute separate (.exercise .declaration .caller (.write 8)) =
      some (.undef,realm separate (.ordinary "foo")
        [(4,receiver,[GeneratorMeta.num 8])]) := by kernel_rfl

end JsProof.Test262.FunctionAccess.Tests

#print axioms JsProof.Test262.FunctionAccess.Field
#print axioms JsProof.Test262.FunctionAccess.property
#print axioms JsProof.Test262.FunctionAccess.Thrower
#print axioms JsProof.Test262.FunctionAccess.Thrower.id
#print axioms JsProof.Test262.FunctionAccess.Layout
#print axioms JsProof.Test262.FunctionAccess.standard
#print axioms JsProof.Test262.FunctionAccess.separate
#print axioms JsProof.Test262.FunctionAccess.poison
#print axioms JsProof.Test262.FunctionAccess.parent
#print axioms JsProof.Test262.FunctionAccess.Subject
#print axioms JsProof.Test262.FunctionAccess.target
#print axioms JsProof.Test262.FunctionAccess.boundWrapper
#print axioms JsProof.Test262.FunctionAccess.active
#print axioms JsProof.Test262.FunctionAccess.constructor
#print axioms JsProof.Test262.FunctionAccess.prototype
#print axioms JsProof.Test262.FunctionAccess.additional
#print axioms JsProof.Test262.FunctionAccess.Log
#print axioms JsProof.Test262.FunctionAccess.Store
#print axioms JsProof.Test262.FunctionAccess.thrower
#print axioms JsProof.Test262.FunctionAccess.plain
#print axioms JsProof.Test262.FunctionAccess.realm
#print axioms JsProof.Test262.FunctionAccess.invoke
#print axioms JsProof.Test262.FunctionAccess.receiver
#print axioms JsProof.Test262.FunctionAccess.shared
#print axioms JsProof.Test262.FunctionAccess.split_layout
#print axioms JsProof.Test262.FunctionAccess.absence
#print axioms JsProof.Test262.FunctionAccess.inherited
#print axioms JsProof.Test262.FunctionAccess.callable_shape
#print axioms JsProof.Test262.FunctionAccess.binding
#print axioms JsProof.Test262.FunctionAccess.readEvent
#print axioms JsProof.Test262.FunctionAccess.writeEvent
#print axioms JsProof.Test262.FunctionAccess.hit
#print axioms JsProof.Test262.FunctionAccess.getter
#print axioms JsProof.Test262.FunctionAccess.setter
#print axioms JsProof.Test262.FunctionAccess.empty_walk
#print axioms JsProof.Test262.FunctionAccess.hidden_keys
#print axioms JsProof.Test262.FunctionAccess.assigned
#print axioms JsProof.Test262.FunctionAccess.constructed
#print axioms JsProof.Test262.FunctionAccess.Mode
#print axioms JsProof.Test262.FunctionAccess.Mode.includes
#print axioms JsProof.Test262.FunctionAccess.Origin
#print axioms JsProof.Test262.FunctionAccess.Origin.display
#print axioms JsProof.Test262.FunctionAccess.Origin.subject
#print axioms JsProof.Test262.FunctionAccess.Origin.needsStrict
#print axioms JsProof.Test262.FunctionAccess.Test
#print axioms JsProof.Test262.FunctionAccess.Query
#print axioms JsProof.Test262.FunctionAccess.Program
#print axioms JsProof.Test262.FunctionAccess.Program.needsStrict
#print axioms JsProof.Test262.FunctionAccess.Program.subject
#print axioms JsProof.Test262.FunctionAccess.admits
#print axioms JsProof.Test262.FunctionAccess.safe_mode
#print axioms JsProof.Test262.FunctionAccess.readThrows
#print axioms JsProof.Test262.FunctionAccess.writeThrows
#print axioms JsProof.Test262.FunctionAccess.query
#print axioms JsProof.Test262.FunctionAccess.enumerate
#print axioms JsProof.Test262.FunctionAccess.exercise
#print axioms JsProof.Test262.FunctionAccess.testBound
#print axioms JsProof.Test262.FunctionAccess.construct
#print axioms JsProof.Test262.FunctionAccess.execute
#print axioms JsProof.Test262.FunctionAccess.observation
#print axioms JsProof.Test262.FunctionAccess.calls
#print axioms JsProof.Test262.FunctionAccess.series
#print axioms JsProof.Test262.FunctionAccess.outcome
#print axioms JsProof.Test262.FunctionAccess.inspect_value
#print axioms JsProof.Test262.FunctionAccess.read_throws
#print axioms JsProof.Test262.FunctionAccess.write_throws
#print axioms JsProof.Test262.FunctionAccess.accessed
#print axioms JsProof.Test262.FunctionAccess.all_four
#print axioms JsProof.Test262.FunctionAccess.instance_read
#print axioms JsProof.Test262.FunctionAccess.check
#print axioms JsProof.Test262.FunctionAccess.execute_exact
#print axioms JsProof.Test262.FunctionAccess.exact_iff
#print axioms JsProof.Test262.FunctionAccess.Observed
#print axioms JsProof.Test262.FunctionAccess.check_iff
#print axioms JsProof.Test262.FunctionAccess.lex
#print axioms JsProof.Test262.FunctionAccess.scanned
#print axioms JsProof.Test262.FunctionAccess.field
#print axioms JsProof.Test262.FunctionAccess.propertyName
#print axioms JsProof.Test262.FunctionAccess.loop
#print axioms JsProof.Test262.FunctionAccess.body
#print axioms JsProof.Test262.FunctionAccess.dynamic
#print axioms JsProof.Test262.FunctionAccess.checkedBody
#print axioms JsProof.Test262.FunctionAccess.dynamic_sound
#print axioms JsProof.Test262.FunctionAccess.thrown
#print axioms JsProof.Test262.FunctionAccess.access
#print axioms JsProof.Test262.FunctionAccess.use
#print axioms JsProof.Test262.FunctionAccess.constructorBody
#print axioms JsProof.Test262.FunctionAccess.typedDeclaration
#print axioms JsProof.Test262.FunctionAccess.expression
#print axioms JsProof.Test262.FunctionAccess.descriptor
#print axioms JsProof.Test262.FunctionAccess.ownCheck
#print axioms JsProof.Test262.FunctionAccess.inCheck
#print axioms JsProof.Test262.FunctionAccess.inheritedDeclaration
#print axioms JsProof.Test262.FunctionAccess.callback
#print axioms JsProof.Test262.FunctionAccess.newReceiver
#print axioms JsProof.Test262.FunctionAccess.hidden
#print axioms JsProof.Test262.FunctionAccess.pair
#print axioms JsProof.Test262.FunctionAccess.bound
#print axioms JsProof.Test262.FunctionAccess.statement
#print axioms JsProof.Test262.FunctionAccess.interior
#print axioms JsProof.Test262.FunctionAccess.verifyNested
#print axioms JsProof.Test262.FunctionAccess.read
#print axioms JsProof.Test262.FunctionAccess.Linked
#print axioms JsProof.Test262.FunctionAccess.linked
#print axioms JsProof.Test262.FunctionAccess.Pass
#print axioms JsProof.Test262.FunctionAccess.pass
#print axioms JsProof.Test262.FunctionAccess.pass_both
#print axioms JsProof.Test262.FunctionAccess.replay
#print axioms JsProof.Test262.FunctionAccess.Pass.trace
#print axioms JsProof.Test262.FunctionAccess.Tests.nested
#print axioms JsProof.Test262.FunctionAccess.Tests.wrapper
#print axioms JsProof.Test262.FunctionAccess.Tests.no_directive
#print axioms JsProof.Test262.FunctionAccess.Tests.escaped
#print axioms JsProof.Test262.FunctionAccess.Tests.escaped_top
#print axioms JsProof.Test262.FunctionAccess.Tests.extra_inner
#print axioms JsProof.Test262.FunctionAccess.Tests.extra_outer
#print axioms JsProof.Test262.FunctionAccess.Tests.instanceData
#print axioms JsProof.Test262.FunctionAccess.Tests.wrongValue
#print axioms JsProof.Test262.FunctionAccess.Tests.wrongReceiver
#print axioms JsProof.Test262.FunctionAccess.Tests.readStrict
#print axioms JsProof.Test262.FunctionAccess.Tests.invalidStrict
#print axioms JsProof.Test262.FunctionAccess.Tests.ownStrict
#print axioms JsProof.Test262.FunctionAccess.Tests.descriptorStrict
#print axioms JsProof.Test262.FunctionAccess.Tests.inheritedStrict
#print axioms JsProof.Test262.FunctionAccess.Tests.modeMismatch
#print axioms JsProof.Test262.FunctionAccess.Tests.forbiddenReceiver
