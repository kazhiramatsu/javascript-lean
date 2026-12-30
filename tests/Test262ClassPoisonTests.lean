import Test262ClassPoison
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ClassPoison.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example (a : FunctionAccess.Layout) : Heritage.Observed a := Heritage.observed a
example (a : FunctionAccess.Layout) : (after a true (after a false [])).length = 8 := rfl
example (a : FunctionAccess.Layout) : (current a true .afterBoth []).node 13 = some rhs := rfl
example (a : FunctionAccess.Layout) : (current a true .afterBoth []).node 9 = some rhs := rfl
example : inspect "class BaseClass{}assert.sameValue(BaseClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(BaseClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return BaseClass.caller;});assert.throws(TypeError,function(){BaseClass.caller={};});assert.throws(TypeError,function(){return BaseClass.arguments;});assert.throws(TypeError,function(){BaseClass.arguments={};});class SubClass extends BaseClass{}assert.sameValue(SubClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(SubClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return SubClass.caller;});assert.throws(TypeError,function(){SubClass.caller={};});assert.throws(TypeError,function(){return SubClass.arguments;});assert.throws(TypeError,function(){SubClass.arguments={};});" = some true := by kernel_rfl
example : inspect "var BaseClass=class{};assert.sameValue(BaseClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(BaseClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return BaseClass.caller;});assert.throws(TypeError,function(){BaseClass.caller={};});assert.throws(TypeError,function(){return BaseClass.arguments;});assert.throws(TypeError,function(){BaseClass.arguments={};});var SubClass=class extends BaseClass{};assert.sameValue(SubClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(SubClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return SubClass.caller;});assert.throws(TypeError,function(){SubClass.caller={};});assert.throws(TypeError,function(){return SubClass.arguments;});assert.throws(TypeError,function(){SubClass.arguments={};});" = some true := by kernel_rfl
example : inspect "var D=class extends function(){/* inside heritage */arguments.callee;}{};assert.throws(TypeError,function(){Object.getPrototypeOf(D).arguments;});assert.throws(TypeError,function(){new D;});" = some true := by kernel_rfl
example : inspect "var BaseClass=class{};assert.sameValue(BaseClass.hasOwnProperty(\"caller\"),true,'control');assert.sameValue(BaseClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return BaseClass.caller;});assert.throws(TypeError,function(){BaseClass.caller={};});assert.throws(TypeError,function(){return BaseClass.arguments;});assert.throws(TypeError,function(){BaseClass.arguments={};});var SubClass=class extends BaseClass{};assert.sameValue(SubClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(SubClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return SubClass.caller;});assert.throws(TypeError,function(){SubClass.caller={};});assert.throws(TypeError,function(){return SubClass.arguments;});assert.throws(TypeError,function(){SubClass.arguments={};});" = some false := by kernel_rfl
example : inspect "class BaseClass{}assert.sameValue(BaseClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(BaseClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return\nBaseClass.caller;});assert.throws(TypeError,function(){BaseClass.caller={};});assert.throws(TypeError,function(){return BaseClass.arguments;});assert.throws(TypeError,function(){BaseClass.arguments={};});class SubClass extends BaseClass{}assert.sameValue(SubClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(SubClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return SubClass.caller;});assert.throws(TypeError,function(){SubClass.caller={};});assert.throws(TypeError,function(){return SubClass.arguments;});assert.throws(TypeError,function(){SubClass.arguments={};});" = none := by kernel_rfl
example : inspect "var BaseClass=class{};assert.sameValue(BaseClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(BaseClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return BaseClass.caller;});assert.throws(TypeError,function(){BaseClass.caller={};});assert.throws(TypeError,function(){return BaseClass.arguments;});assert.throws(TypeError,function(){BaseClass.arguments={};});var SubClass=class extends SubClass{};assert.sameValue(SubClass.hasOwnProperty(\"caller\"),false,'control');assert.sameValue(SubClass.hasOwnProperty(\"arguments\"),false,'control');assert.throws(TypeError,function(){return SubClass.caller;});assert.throws(TypeError,function(){SubClass.caller={};});assert.throws(TypeError,function(){return SubClass.arguments;});assert.throws(TypeError,function(){SubClass.arguments={};});" = none := by kernel_rfl
example : inspect "var D=class extends function(){/* inside heritage */arguments.caller;}{};assert.throws(TypeError,function(){Object.getPrototypeOf(D).arguments;});assert.throws(TypeError,function(){new D;});" = none := by kernel_rfl
example : inspect "var D=class extends function(){/* inside heritage */arguments.callee;}{};assert.throws(TypeError,function(){Object.getPrototypeOf(D).arguments;});assert.throws(TypeError,function(){new D();});" = none := by kernel_rfl

end JsProof.Test262.ClassPoison.Tests

#print axioms JsProof.Test262.ClassPoison.begin
#print axioms JsProof.Test262.ClassPoison.root
#print axioms JsProof.Test262.ClassPoison.rhs
#print axioms JsProof.Test262.ClassPoison.Point
#print axioms JsProof.Test262.ClassPoison.Point.heap
#print axioms JsProof.Test262.ClassPoison.parentDone
#print axioms JsProof.Test262.ClassPoison.derived
#print axioms JsProof.Test262.ClassPoison.subject
#print axioms JsProof.Test262.ClassPoison.first
#print axioms JsProof.Test262.ClassPoison.snapshot
#print axioms JsProof.Test262.ClassPoison.view
#print axioms JsProof.Test262.ClassPoison.current
#print axioms JsProof.Test262.ClassPoison.declaration
#print axioms JsProof.Test262.ClassPoison.location
#print axioms JsProof.Test262.ClassPoison.chains
#print axioms JsProof.Test262.ClassPoison.missing
#print axioms JsProof.Test262.ClassPoison.depth
#print axioms JsProof.Test262.ClassPoison.found
#print axioms JsProof.Test262.ClassPoison.readLog
#print axioms JsProof.Test262.ClassPoison.writeLog
#print axioms JsProof.Test262.ClassPoison.get_restricted
#print axioms JsProof.Test262.ClassPoison.set_restricted
#print axioms JsProof.Test262.ClassPoison.nameOf
#print axioms JsProof.Test262.ClassPoison.reserve
#print axioms JsProof.Test262.ClassPoison.init
#print axioms JsProof.Test262.ClassPoison.Names
#print axioms JsProof.Test262.ClassPoison.declarations
#print axioms JsProof.Test262.ClassPoison.Expectations
#print axioms JsProof.Test262.ClassPoison.Expectations.good
#print axioms JsProof.Test262.ClassPoison.round
#print axioms JsProof.Test262.ClassPoison.after
#print axioms JsProof.Test262.ClassPoison.Trap
#print axioms JsProof.Test262.ClassPoison.Group
#print axioms JsProof.Test262.ClassPoison.group_iff
#print axioms JsProof.Test262.ClassPoison.Sequence
#print axioms JsProof.Test262.ClassPoison.sequence_iff
#print axioms JsProof.Test262.ClassPoison.Heritage.ordinary
#print axioms JsProof.Test262.ClassPoison.Heritage.made
#print axioms JsProof.Test262.ClassPoison.Heritage.ready
#print axioms JsProof.Test262.ClassPoison.Heritage.initial
#print axioms JsProof.Test262.ClassPoison.Heritage.logged
#print axioms JsProof.Test262.ClassPoison.Heritage.born
#print axioms JsProof.Test262.ClassPoison.Heritage.access
#print axioms JsProof.Test262.ClassPoison.Heritage.callee
#print axioms JsProof.Test262.ClassPoison.Heritage.body
#print axioms JsProof.Test262.ClassPoison.Heritage.strict_body
#print axioms JsProof.Test262.ClassPoison.Heritage.stopped
#print axioms JsProof.Test262.ClassPoison.Heritage.outside
#print axioms JsProof.Test262.ClassPoison.Heritage.Fault
#print axioms JsProof.Test262.ClassPoison.Heritage.invokeBase
#print axioms JsProof.Test262.ClassPoison.Heritage.ops
#print axioms JsProof.Test262.ClassPoison.Heritage.interrupted
#print axioms JsProof.Test262.ClassPoison.Heritage.Observed
#print axioms JsProof.Test262.ClassPoison.Heritage.observed
#print axioms JsProof.Test262.ClassPoison.lex
#print axioms JsProof.Test262.ClassPoison.Program
#print axioms JsProof.Test262.ClassPoison.trigger
#print axioms JsProof.Test262.ClassPoison.close
#print axioms JsProof.Test262.ClassPoison.own
#print axioms JsProof.Test262.ClassPoison.propertyTests
#print axioms JsProof.Test262.ClassPoison.group
#print axioms JsProof.Test262.ClassPoison.hierarchy
#print axioms JsProof.Test262.ClassPoison.callee
#print axioms JsProof.Test262.ClassPoison.parse
#print axioms JsProof.Test262.ClassPoison.approved
#print axioms JsProof.Test262.ClassPoison.Effects
#print axioms JsProof.Test262.ClassPoison.approved_iff
#print axioms JsProof.Test262.ClassPoison.Pass
#print axioms JsProof.Test262.ClassPoison.verified
#print axioms JsProof.Test262.ClassPoison.Pass.replay
