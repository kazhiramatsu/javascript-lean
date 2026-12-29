import Test262GlobalPrimitive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GlobalPrimitive.Tests

open JsProof.Values

def inspect (m : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved m)

example : Mode.strict.allows false = false := by kernel_rfl
example : Mode.sloppy.allows true = false := by kernel_rfl
example : Mode.direct.allows true = true := by kernel_rfl

example : inspect .both "var desc=Object.getOwnPropertyDescriptor(this,\"undefined\");assert.sameValue(desc.writable,false,\"expect writable\");assert.sameValue(desc.enumerable,false,\"expect enumerable\");assert.sameValue(desc.configurable,false,\"expect configurable\");" = some true := by kernel_rfl
example : inspect .both "assert.sameValue(typeof(Infinity),\"number\",\"n\");assert.sameValue(isFinite(Infinity),false,\"f\");assert.sameValue(isNaN(Infinity),false,\"NaN\");assert.sameValue(Infinity,Number.POSITIVE_INFINITY,\"positive\");" = some true := by kernel_rfl
example : inspect .both "for(var prop in this){assert.notSameValue(prop,\"Infinity\",\"hidden\");}" = some true := by kernel_rfl
example : inspect .both "for(var prop in this){if(prop===\"undefined\"){throw new Test262Error(\"unexpected\");}}" = some true := by kernel_rfl
example : inspect .sloppy "assert.sameValue(delete Infinity,false,\"nonconfigurable\");" = some true := by kernel_rfl
example : inspect .sloppy "NaN=true;assert.notSameValue(typeof(NaN),\"boolean\",\"readonly\");" = some true := by kernel_rfl
example : inspect .sloppy "undefined=123;assert.sameValue(typeof undefined,\"undefined\",\"unmodified\");var nosuchproperty;assert.sameValue(nosuchproperty,undefined,\"no property\");" = some true := by kernel_rfl
example : inspect .sloppy "var newProperty=undefined=56;assert.sameValue(newProperty,56,\"rhs retained\");" = some true := by kernel_rfl
example : inspect .sloppy "if(delete undefined !== false) {throw new Test262Error(\"received \"+(delete undefined));}" = some true := by kernel_rfl
example : inspect .strict "var global=this;assert.throws(TypeError,function(){global['undefined']=8;});assert.sameValue(global['undefined'],void 0);assert.sameValue(undefined,void 0);" = some true := by kernel_rfl
example : inspect .direct "if(typeof(undefined) !== \"undefined\") {throw new Test262Error(\"received \"+(typeof(undefined)));}if(undefined !== void 0) {throw new Test262Error(\"received \"+(undefined));}if(undefined !== eval('var x')) {throw new Test262Error(\"received \"+(undefined));}" = some true := by kernel_rfl
example : inspect .strict "assert.sameValue(delete Infinity,false,\"nonconfigurable\");" = some false := by kernel_rfl
example : inspect .sloppy "var global=this;assert.throws(TypeError,function(){global['undefined']=8;});assert.sameValue(global['undefined'],void 0);assert.sameValue(undefined,void 0);" = some false := by kernel_rfl
example : inspect .both "NaN=true;assert.notSameValue(typeof(NaN),\"boolean\",\"readonly\");" = some false := by kernel_rfl
example : inspect .both "if(typeof(undefined) !== \"undefined\") {throw new Test262Error(\"received \"+(typeof(undefined)));}if(undefined !== void 0) {throw new Test262Error(\"received \"+(undefined));}if(undefined !== eval('var x')) {throw new Test262Error(\"received \"+(undefined));}" = some false := by kernel_rfl
example : inspect .direct "for(var prop in this){assert.notSameValue(prop,\"Infinity\",\"hidden\");}" = some false := by kernel_rfl
example : inspect .both "var desc=Object.getOwnPropertyDescriptor(this,\"undefined\");assert.sameValue(desc.writable,true,\"expect writable\");assert.sameValue(desc.enumerable,false,\"expect enumerable\");assert.sameValue(desc.configurable,false,\"expect configurable\");" = some false := by kernel_rfl
example : inspect .both "var desc=Object.getOwnPropertyDescriptor(this,\"String\");assert.sameValue(desc.writable,false,\"expect writable\");assert.sameValue(desc.enumerable,false,\"expect enumerable\");assert.sameValue(desc.configurable,false,\"expect configurable\");" = none := by kernel_rfl
example : inspect .both "var desc=Object.getOwnPropertyDescriptor(this,\"undefined\");assert.sameValue(desc.writable,false,\"expect writable\");assert.sameValue(desc.enumerable,false,\"expect enumerable\");assert.sameValue(desc.value,false,\"expect configurable\");" = none := by kernel_rfl
example : inspect .both "assert.sameValue(typeof(Infinity),\"number\",\"n\");assert.sameValue(isFinite(Infinity),false,\"f\");assert.sameValue(isNaN(Infinity),false,\"NaN\");assert.sameValue(Infinity,Number.NEGATIVE_INFINITY,\"positive\");" = none := by kernel_rfl
example : inspect .both "assert.sameValue(typeof(Infinity),\"number\",\"n\");assert.sameValue(isFinite(Infinity),true,\"f\");assert.sameValue(isNaN(Infinity),false,\"NaN\");assert.sameValue(Infinity,Number.POSITIVE_INFINITY,\"positive\");" = some false := by kernel_rfl
example : inspect .both "for(var prop in this){assert.notSameValue(x,\"Infinity\",\"hidden\");}" = none := by kernel_rfl
example : inspect .both "for(var prop in this){if(prop===\"undefined\"){throw\n new Test262Error(\"unexpected\");}}" = none := by kernel_rfl
example : inspect .sloppy "assert.sameValue(delete Infinity,true,\"nonconfigurable\");" = some false := by kernel_rfl
example : inspect .sloppy "NaN=true;assert.notSameValue(typeof(NaN),\"number\",\"readonly\");" = some false := by kernel_rfl
example : inspect .sloppy "var newProperty=undefined=56;assert.sameValue(newProperty,55,\"rhs retained\");" = some false := by kernel_rfl
example : inspect .sloppy "undefined=0123;assert.sameValue(typeof undefined,\"undefined\",\"unmodified\");var nosuchproperty;assert.sameValue(nosuchproperty,undefined,\"no property\");" = none := by kernel_rfl
example : inspect .strict "var global=this;assert.throws(Error,function(){global['undefined']=8;});assert.sameValue(global['undefined'],void 0);assert.sameValue(undefined,void 0);" = none := by kernel_rfl
example : inspect .strict "var global=null;assert.throws(TypeError,function(){global['undefined']=8;});assert.sameValue(global['undefined'],void 0);assert.sameValue(undefined,void 0);" = none := by kernel_rfl
example : inspect .direct "if(typeof(undefined) !== \"undefined\") {throw new Test262Error(\"received \"+(typeof(undefined)));}if(undefined !== void 0) {throw new Test262Error(\"received \"+(undefined));}if(undefined !== eval('var x;eval(x);')) {throw new Test262Error(\"received \"+(undefined));}" = some false := by kernel_rfl
example : inspect .direct "if(typeof(undefined) ! == \"undefined\") {throw new Test262Error(\"received \"+(typeof(undefined)));}if(undefined !== void 0) {throw new Test262Error(\"received \"+(undefined));}if(undefined !== eval('var x')) {throw new Test262Error(\"received \"+(undefined));}" = none := by kernel_rfl
example : inspect .direct "if(typeof(undefined) !== \"undefined\") {throw new Test262Error(\"received \"+(typeof(undefined)));}if(undefined !== void 0) {throw new Test262Error(\"received \"+(undefined));}if(undefined !== eval('var x')) {throw new Test262Error(\"received \"+(undefined));}eval('var x');" = none := by kernel_rfl
example : inspect .sloppy "if(delete Infinity !== false) {throw new Test262Error(\"received \"+(delete undefined));}" = none := by kernel_rfl

end JsProof.Test262.GlobalPrimitive.Tests

#print axioms JsProof.Test262.GlobalPrimitive.V
#print axioms JsProof.Test262.GlobalPrimitive.Name
#print axioms JsProof.Test262.GlobalPrimitive.Name.word
#print axioms JsProof.Test262.GlobalPrimitive.Name.value
#print axioms JsProof.Test262.GlobalPrimitive.Name.site
#print axioms JsProof.Test262.GlobalPrimitive.Name.key
#print axioms JsProof.Test262.GlobalPrimitive.Name.fixed
#print axioms JsProof.Test262.GlobalPrimitive.standard
#print axioms JsProof.Test262.GlobalPrimitive.kind
#print axioms JsProof.Test262.GlobalPrimitive.Fixed
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.load
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.remove
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.hidden
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.reject
#print axioms JsProof.Test262.GlobalPrimitive.finish
#print axioms JsProof.Test262.GlobalPrimitive.Assign
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.assign_iff
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.retained
#print axioms JsProof.Test262.GlobalPrimitive.locked
#print axioms JsProof.Test262.GlobalPrimitive.root
#print axioms JsProof.Test262.GlobalPrimitive.root_fixed
#print axioms JsProof.Test262.GlobalPrimitive.Fixed.fresh
#print axioms JsProof.Test262.GlobalPrimitive.Variable
#print axioms JsProof.Test262.GlobalPrimitive.Variable.word
#print axioms JsProof.Test262.GlobalPrimitive.Variable.key
#print axioms JsProof.Test262.GlobalPrimitive.apart
#print axioms JsProof.Test262.GlobalPrimitive.holder
#print axioms JsProof.Test262.GlobalPrimitive.declare
#print axioms JsProof.Test262.GlobalPrimitive.declare_fresh
#print axioms JsProof.Test262.GlobalPrimitive.script_var
#print axioms JsProof.Test262.GlobalPrimitive.declared_fixed
#print axioms JsProof.Test262.GlobalPrimitive.initial_var
#print axioms JsProof.Test262.GlobalPrimitive.setVar
#print axioms JsProof.Test262.GlobalPrimitive.Committed
#print axioms JsProof.Test262.GlobalPrimitive.stored
#print axioms JsProof.Test262.GlobalPrimitive.chain
#print axioms JsProof.Test262.GlobalPrimitive.alias_strict
#print axioms JsProof.Test262.GlobalPrimitive.evalHeap
#print axioms JsProof.Test262.GlobalPrimitive.direct_var
#print axioms JsProof.Test262.GlobalPrimitive.snapshot
#print axioms JsProof.Test262.GlobalPrimitive.Field
#print axioms JsProof.Test262.GlobalPrimitive.Field.label
#print axioms JsProof.Test262.GlobalPrimitive.Field.bit
#print axioms JsProof.Test262.GlobalPrimitive.snapshot_own
#print axioms JsProof.Test262.GlobalPrimitive.packet
#print axioms JsProof.Test262.GlobalPrimitive.shown
#print axioms JsProof.Test262.GlobalPrimitive.descriptor
#print axioms JsProof.Test262.GlobalPrimitive.loopVar
#print axioms JsProof.Test262.GlobalPrimitive.Iterated
#print axioms JsProof.Test262.GlobalPrimitive.enumerated
#print axioms JsProof.Test262.GlobalPrimitive.infGlobal
#print axioms JsProof.Test262.GlobalPrimitive.number
#print axioms JsProof.Test262.GlobalPrimitive.numeric
#print axioms JsProof.Test262.GlobalPrimitive.positive_infinity
#print axioms JsProof.Test262.GlobalPrimitive.Mode
#print axioms JsProof.Test262.GlobalPrimitive.Mode.allows
#print axioms JsProof.Test262.GlobalPrimitive.Program
#print axioms JsProof.Test262.GlobalPrimitive.Program.mode
#print axioms JsProof.Test262.GlobalPrimitive.num
#print axioms JsProof.Test262.GlobalPrimitive.Program.Agrees
#print axioms JsProof.Test262.GlobalPrimitive.approved
#print axioms JsProof.Test262.GlobalPrimitive.EvalVar
#print axioms JsProof.Test262.GlobalPrimitive.eval_var
#print axioms JsProof.Test262.GlobalPrimitive.Effect
#print axioms JsProof.Test262.GlobalPrimitive.effects
#print axioms JsProof.Test262.GlobalPrimitive.Runs
#print axioms JsProof.Test262.GlobalPrimitive.approved_iff
#print axioms JsProof.Test262.GlobalPrimitive.read
#print axioms JsProof.Test262.GlobalPrimitive.scan
#print axioms JsProof.Test262.GlobalPrimitive.lex
#print axioms JsProof.Test262.GlobalPrimitive.name
#print axioms JsProof.Test262.GlobalPrimitive.string
#print axioms JsProof.Test262.GlobalPrimitive.numberLit
#print axioms JsProof.Test262.GlobalPrimitive.boolean
#print axioms JsProof.Test262.GlobalPrimitive.message
#print axioms JsProof.Test262.GlobalPrimitive.start
#print axioms JsProof.Test262.GlobalPrimitive.field
#print axioms JsProof.Test262.GlobalPrimitive.fields
#print axioms JsProof.Test262.GlobalPrimitive.predicate
#print axioms JsProof.Test262.GlobalPrimitive.infinity
#print axioms JsProof.Test262.GlobalPrimitive.refused
#print axioms JsProof.Test262.GlobalPrimitive.removed
#print axioms JsProof.Test262.GlobalPrimitive.hidden
#print axioms JsProof.Test262.GlobalPrimitive.missing
#print axioms JsProof.Test262.GlobalPrimitive.chained
#print axioms JsProof.Test262.GlobalPrimitive.through
#print axioms JsProof.Test262.GlobalPrimitive.fails
#print axioms JsProof.Test262.GlobalPrimitive.cond
#print axioms JsProof.Test262.GlobalPrimitive.deleted
#print axioms JsProof.Test262.GlobalPrimitive.evaluated
#print axioms JsProof.Test262.GlobalPrimitive.parse
#print axioms JsProof.Test262.GlobalPrimitive.Pass
#print axioms JsProof.Test262.GlobalPrimitive.verified
#print axioms JsProof.Test262.GlobalPrimitive.Pass.replay
#print axioms JsProof.Test262.GlobalPrimitive.Pass.strict_refusal
#print axioms JsProof.Test262.GlobalPrimitive.Pass.direct_value
