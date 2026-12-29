import Test262ScalarConstructor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ScalarConstructor.Tests

open JsProof.Values

def inspect (m : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved m)

example : Mode.strictHelper.allows false = false := by kernel_rfl
example : Mode.strictHelper.allows true = true := by kernel_rfl
example : ¬ Pass .strictHelper false s := fun run => Bool.false_ne_true run.1
example : Hidden := hidden
example : Missing := missing

example : inspect .bare "assert(!BigInt.hasOwnProperty('parseInt'),\"absent\");" = some true := by kernel_rfl
example : inspect .bare "for(x in Boolean){assert.notSameValue(x,'prototype');}assert(!Boolean.propertyIsEnumerable(\"prototype\"));" = some true := by kernel_rfl
example : inspect .helper "var x=Boolean.prototype;verifyNotWritable(Boolean,'prototype',null,1);assert.sameValue(Boolean.prototype,x);" = some true := by kernel_rfl
example : inspect .strictHelper "verifyNotConfigurable(Boolean,'prototype');assert.throws(TypeError,()=>{delete Boolean.prototype;},'delete');" = some true := by kernel_rfl
example : inspect .bare "assert(!BigInt.hasOwnProperty('asIntN'),\"absent\");" = some false := by kernel_rfl
example : inspect .bare "for(x in Boolean){assert.notSameValue(x,'length');}assert(!Boolean.propertyIsEnumerable(\"prototype\"));" = some false := by kernel_rfl
example : inspect .helper "var x=Boolean.prototype;verifyNotWritable(Boolean,'constructor',null,1);assert.sameValue(Boolean.prototype,x);" = some false := by kernel_rfl
example : inspect .strictHelper "verifyNotConfigurable(Boolean,'length');assert.throws(TypeError,()=>{delete Boolean.prototype;},'delete');" = some false := by kernel_rfl
example : inspect .helper "var x=Boolean.prototype;verifyNotWritable(Boolean,'prototype',null,0);assert.sameValue(Boolean.prototype,x);" = some false := by kernel_rfl
example : inspect .strictHelper "verifyNotConfigurable(Boolean,'prototype');assert.throws(TypeError,()\n=>{delete Boolean.prototype;},'delete');" = none := by kernel_rfl
example : inspect .bare "for(var x in Boolean){assert.notSameValue(x,'prototype');}assert(!Boolean.propertyIsEnumerable(\"prototype\"));" = none := by kernel_rfl
example : inspect .bare "assert(!BigInt.hasOwnProperty('parseInt'),\"absent\");ignored;" = none := by kernel_rfl
example : inspect .helper "verifyNotConfigurable(Boolean,'prototype');assert.throws(TypeError,()=>{delete Boolean.prototype;},'delete');" = some false := by kernel_rfl
example : inspect .strictHelper "var x=Boolean.prototype;verifyNotWritable(Boolean,'prototype',null,1);assert.sameValue(Boolean.prototype,x);" = some false := by kernel_rfl


end JsProof.Test262.ScalarConstructor.Tests

#print axioms JsProof.Test262.ScalarConstructor.boolId
#print axioms JsProof.Test262.ScalarConstructor.bigintId
#print axioms JsProof.Test262.ScalarConstructor.boolProto
#print axioms JsProof.Test262.ScalarConstructor.bigintProto
#print axioms JsProof.Test262.ScalarConstructor.bind
#print axioms JsProof.Test262.ScalarConstructor.env
#print axioms JsProof.Test262.ScalarConstructor.boolNode
#print axioms JsProof.Test262.ScalarConstructor.statics
#print axioms JsProof.Test262.ScalarConstructor.bigintNode
#print axioms JsProof.Test262.ScalarConstructor.builtins
#print axioms JsProof.Test262.ScalarConstructor.fresh
#print axioms JsProof.Test262.ScalarConstructor.prototypeKey
#print axioms JsProof.Test262.ScalarConstructor.protoValue
#print axioms JsProof.Test262.ScalarConstructor.descriptor
#print axioms JsProof.Test262.ScalarConstructor.static_tables
#print axioms JsProof.Test262.ScalarConstructor.builtin_links
#print axioms JsProof.Test262.ScalarConstructor.present
#print axioms JsProof.Test262.ScalarConstructor.fixed
#print axioms JsProof.Test262.ScalarConstructor.invisible
#print axioms JsProof.Test262.ScalarConstructor.invisible_own
#print axioms JsProof.Test262.ScalarConstructor.quiet_node
#print axioms JsProof.Test262.ScalarConstructor.quiet
#print axioms JsProof.Test262.ScalarConstructor.no_iterations
#print axioms JsProof.Test262.ScalarConstructor.bool
#print axioms JsProof.Test262.ScalarConstructor.trial
#print axioms JsProof.Test262.ScalarConstructor.name
#print axioms JsProof.Test262.ScalarConstructor.binding
#print axioms JsProof.Test262.ScalarConstructor.declared
#print axioms JsProof.Test262.ScalarConstructor.saved
#print axioms JsProof.Test262.ScalarConstructor.Binding
#print axioms JsProof.Test262.ScalarConstructor.assigned
#print axioms JsProof.Test262.ScalarConstructor.Snapshot
#print axioms JsProof.Test262.ScalarConstructor.inspect
#print axioms JsProof.Test262.ScalarConstructor.WriteEffect
#print axioms JsProof.Test262.ScalarConstructor.write
#print axioms JsProof.Test262.ScalarConstructor.DeleteEffect
#print axioms JsProof.Test262.ScalarConstructor.deletion
#print axioms JsProof.Test262.ScalarConstructor.inherited
#print axioms JsProof.Test262.ScalarConstructor.own
#print axioms JsProof.Test262.ScalarConstructor.propertyIsEnumerable
#print axioms JsProof.Test262.ScalarConstructor.Hidden
#print axioms JsProof.Test262.ScalarConstructor.hidden
#print axioms JsProof.Test262.ScalarConstructor.Missing
#print axioms JsProof.Test262.ScalarConstructor.missing
#print axioms JsProof.Test262.ScalarConstructor.lex
#print axioms JsProof.Test262.ScalarConstructor.Mode
#print axioms JsProof.Test262.ScalarConstructor.Mode.allows
#print axioms JsProof.Test262.ScalarConstructor.Program
#print axioms JsProof.Test262.ScalarConstructor.probe
#print axioms JsProof.Test262.ScalarConstructor.enumeration
#print axioms JsProof.Test262.ScalarConstructor.attempt
#print axioms JsProof.Test262.ScalarConstructor.remove
#print axioms JsProof.Test262.ScalarConstructor.parse
#print axioms JsProof.Test262.ScalarConstructor.approved
#print axioms JsProof.Test262.ScalarConstructor.Runs
#print axioms JsProof.Test262.ScalarConstructor.approved_iff
#print axioms JsProof.Test262.ScalarConstructor.Pass
#print axioms JsProof.Test262.ScalarConstructor.verified
#print axioms JsProof.Test262.ScalarConstructor.Pass.replay
#print axioms JsProof.Test262.ScalarConstructor.Pass.strict_delete
#print axioms JsProof.Test262.ScalarConstructor.Pass.write
#print axioms JsProof.Test262.ScalarConstructor.Pass.property
