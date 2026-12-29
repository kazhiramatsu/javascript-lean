import Test262EvalBuiltin
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EvalBuiltin.Tests

open JsProof.Values

def inspect (profile : Profile) (s : String) := ((lex s).toOption.bind parse).map (approved profile)

example : privateEval (GeneratorMeta.ascii "o.#f") [] initial = some (.syntaxError,initial) := by kernel_rfl
example : privateEval (GeneratorMeta.ascii "o.#f") [privateName] initial = some (.continueWithAccess,initial) := by kernel_rfl
example : privateEval (GeneratorMeta.ascii "o.f") [] initial = none := by kernel_rfl
example : (world shortened).data evalId lengthKey = some (GeneratorMeta.num 0) := by kernel_rfl

example : inspect .ordinary "if(eval.propertyIsEnumerable(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.propertyIsEnumerable(\"length\")));}var result=true;for(p in eval){if(p===\"length\"){result=false;}}if(result!==true){throw new Test262Error(\"length exposed\");}" = some true := by kernel_rfl
example : inspect .ordinary "if(eval.hasOwnProperty(\"length\") !== true) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}delete eval.length;if(eval.hasOwnProperty(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}if(eval.length === undefined){throw new Test262Error(\"unexpected\");}" = some true := by kernel_rfl
example : inspect .ordinary "if(eval.length !== 1) {throw new Test262Error(\"failed \"+(eval.length));}" = some true := by kernel_rfl
example : inspect .ordinary "try{new eval();}catch(e){if((e instanceof TypeError) !== true) {throw new Test262Error(\"failed \"+(e));}}" = some true := by kernel_rfl
example : inspect .ordinary "if(eval.prototype !== undefined) {throw new Test262Error(\"failed \"+(eval.prototype));}" = some true := by kernel_rfl
example : inspect .ordinary "var x=eval.length; verifyNotWritable(eval,'length',null,Infinity);if(eval.length !== x) {throw new Test262Error(\"failed \"+(eval.length));}" = some false := by kernel_rfl
example : inspect .ordinary "assert.throws(SyntaxError,function(){let o={};eval(\"o.#f\");},\"missing private binding\");" = some false := by kernel_rfl
example : inspect .ordinary "if(eval.hasOwnProperty(\"length\") !== true) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}if(eval.hasOwnProperty(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}if(eval.length === undefined){throw new Test262Error(\"unexpected\");}" = none := by kernel_rfl
example : inspect .ordinary "if(eval.hasOwnProperty(\"length\") !== true) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}delete eval.length;if(eval.hasOwnProperty(\"length\") !== true) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}if(eval.length === undefined){throw new Test262Error(\"unexpected\");}" = some false := by kernel_rfl
example : inspect .ordinary "if(eval.hasOwnProperty(\"length\") !== true) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}delete eval.length;if(eval.hasOwnProperty(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.hasOwnProperty(\"length\")));}if(eval.length === 0){throw new Test262Error(\"unexpected\");}" = none := by kernel_rfl
example : inspect .ordinary "if(eval.propertyIsEnumerable(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.propertyIsEnumerable(\"length\")));}var result=true;for(p in Function){if(p===\"length\"){result=false;}}if(result!==true){throw new Test262Error(\"length exposed\");}" = none := by kernel_rfl
example : inspect .ordinary "if(eval.propertyIsEnumerable(\"length\") !== true) {throw new Test262Error(\"failed \"+(eval.propertyIsEnumerable(\"length\")));}var result=true;for(p in eval){if(p===\"length\"){result=false;}}if(result!==true){throw new Test262Error(\"length exposed\");}" = some false := by kernel_rfl
example : inspect .ordinary "if(eval.propertyIsEnumerable(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.propertyIsEnumerable(\"length\")));}var result=true;for(p in eval){if(p===\"length\"){result=false;}}if(result!==false){throw new Test262Error(\"length exposed\");}" = some false := by kernel_rfl
example : inspect .ordinary "if(eval.length !== 0) {throw new Test262Error(\"failed \"+(eval.length));}" = some false := by kernel_rfl
example : inspect .ordinary "if(eval.length !== 1) {throw\nnew Test262Error(\"failed \"+(eval.length));}" = none := by kernel_rfl
example : inspect .ordinary "try{eval();}catch(e){if((e instanceof TypeError) !== true) {throw new Test262Error(\"failed \"+(e));}}" = none := by kernel_rfl
example : inspect .ordinary "try{new eval();}catch(e){if((e instanceof TypeError) !== false) {throw new Test262Error(\"failed \"+(e));}}" = some false := by kernel_rfl
example : inspect .ordinary "if(eval.name !== undefined) {throw new Test262Error(\"failed \"+(eval.prototype));}" = none := by kernel_rfl
example : inspect .ordinary "var x=eval.length; verifyNotWritable(eval,'length',0,Infinity);if(eval.length !== x) {throw new Test262Error(\"failed \"+(eval.length));}" = none := by kernel_rfl
example : inspect .ordinary "assert.throws(TypeError,function(){let o={};eval(\"o.#f\");},\"missing private binding\");" = none := by kernel_rfl
example : inspect .helper "var x=eval.length; verifyNotWritable(eval,'length',null,Infinity);if(eval.length !== x) {throw new Test262Error(\"failed \"+(eval.length));}" = some true := by kernel_rfl
example : inspect .helper "if(eval.propertyIsEnumerable(\"length\") !== false) {throw new Test262Error(\"failed \"+(eval.propertyIsEnumerable(\"length\")));}var result=true;for(p in eval){if(p===\"length\"){result=false;}}if(result!==true){throw new Test262Error(\"length exposed\");}" = some false := by kernel_rfl
example : inspect .direct "assert.throws(SyntaxError,function(){let o={};eval(\"o.#f\");},\"missing private binding\");" = some true := by kernel_rfl
example : inspect .direct "var x=eval.length; verifyNotWritable(eval,'length',null,Infinity);if(eval.length !== x) {throw new Test262Error(\"failed \"+(eval.length));}" = some false := by kernel_rfl
example : inspect .direct "assert.throws(SyntaxError,function(){let o={};eval(\"o.#g\");},\"missing private binding\");" = some false := by kernel_rfl
example : inspect .direct "assert.throws(SyntaxError,function(){let o={};eval(\"o.#f; o.x=2\");},\"missing private binding\");" = some false := by kernel_rfl

end JsProof.Test262.EvalBuiltin.Tests

#print axioms JsProof.Test262.EvalBuiltin.evalId
#print axioms JsProof.Test262.EvalBuiltin.functionProto
#print axioms JsProof.Test262.EvalBuiltin.builtin
#print axioms JsProof.Test262.EvalBuiltin.errorCtor
#print axioms JsProof.Test262.EvalBuiltin.typeError
#print axioms JsProof.Test262.EvalBuiltin.initial
#print axioms JsProof.Test262.EvalBuiltin.world
#print axioms JsProof.Test262.EvalBuiltin.lengthKey
#print axioms JsProof.Test262.EvalBuiltin.prototypeKey
#print axioms JsProof.Test262.EvalBuiltin.lengthDescriptor
#print axioms JsProof.Test262.EvalBuiltin.realm
#print axioms JsProof.Test262.EvalBuiltin.length
#print axioms JsProof.Test262.EvalBuiltin.no_prototype
#print axioms JsProof.Test262.EvalBuiltin.shortened
#print axioms JsProof.Test262.EvalBuiltin.delete_then_lookup
#print axioms JsProof.Test262.EvalBuiltin.trial
#print axioms JsProof.Test262.EvalBuiltin.not_writable
#print axioms JsProof.Test262.EvalBuiltin.no_iteration
#print axioms JsProof.Test262.EvalBuiltin.no_keys
#print axioms JsProof.Test262.EvalBuiltin.construct
#print axioms JsProof.Test262.EvalBuiltin.caught
#print axioms JsProof.Test262.EvalBuiltin.not_constructor
#print axioms JsProof.Test262.EvalBuiltin.Resolution
#print axioms JsProof.Test262.EvalBuiltin.privateName
#print axioms JsProof.Test262.EvalBuiltin.present
#print axioms JsProof.Test262.EvalBuiltin.present_iff
#print axioms JsProof.Test262.EvalBuiltin.privateEval
#print axioms JsProof.Test262.EvalBuiltin.private_iff
#print axioms JsProof.Test262.EvalBuiltin.localObject
#print axioms JsProof.Test262.EvalBuiltin.SyntaxError
#print axioms JsProof.Test262.EvalBuiltin.syntax_iff
#print axioms JsProof.Test262.EvalBuiltin.declaration
#print axioms JsProof.Test262.EvalBuiltin.scopeHeap
#print axioms JsProof.Test262.EvalBuiltin.saved
#print axioms JsProof.Test262.EvalBuiltin.Saved
#print axioms JsProof.Test262.EvalBuiltin.var_saved
#print axioms JsProof.Test262.EvalBuiltin.Probed
#print axioms JsProof.Test262.EvalBuiltin.probed
#print axioms JsProof.Test262.EvalBuiltin.success
#print axioms JsProof.Test262.EvalBuiltin.EnumerableCheck
#print axioms JsProof.Test262.EvalBuiltin.enumerable
#print axioms JsProof.Test262.EvalBuiltin.Profile
#print axioms JsProof.Test262.EvalBuiltin.Program
#print axioms JsProof.Test262.EvalBuiltin.Program.profile
#print axioms JsProof.Test262.EvalBuiltin.Program.checks
#print axioms JsProof.Test262.EvalBuiltin.approved
#print axioms JsProof.Test262.EvalBuiltin.Observed
#print axioms JsProof.Test262.EvalBuiltin.idle
#print axioms JsProof.Test262.EvalBuiltin.checked_iff
#print axioms JsProof.Test262.EvalBuiltin.Runs
#print axioms JsProof.Test262.EvalBuiltin.approved_iff
#print axioms JsProof.Test262.EvalBuiltin.lex
#print axioms JsProof.Test262.EvalBuiltin.size
#print axioms JsProof.Test262.EvalBuiltin.invoke
#print axioms JsProof.Test262.EvalBuiltin.condition
#print axioms JsProof.Test262.EvalBuiltin.readEnumerable
#print axioms JsProof.Test262.EvalBuiltin.readDelete
#print axioms JsProof.Test262.EvalBuiltin.readHelper
#print axioms JsProof.Test262.EvalBuiltin.readArity
#print axioms JsProof.Test262.EvalBuiltin.readConstruct
#print axioms JsProof.Test262.EvalBuiltin.readPrototype
#print axioms JsProof.Test262.EvalBuiltin.readPrivate
#print axioms JsProof.Test262.EvalBuiltin.parse
#print axioms JsProof.Test262.EvalBuiltin.Pass
#print axioms JsProof.Test262.EvalBuiltin.verified
#print axioms JsProof.Test262.EvalBuiltin.Pass.replay
#print axioms JsProof.Test262.EvalBuiltin.Pass.private_source
