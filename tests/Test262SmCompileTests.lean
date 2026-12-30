import Test262SmCompile
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmCompile.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : inspectBody .asynchronousGen (wrapped []) = some true := by kernel_rfl
example : inspectBody .body (wrapped [35]) = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});assert.throws(SyntaxError,()=>{Reflect.construct(Function,['@case 0'],newTarget);});assert.sameValue(getProtoCalled,false);" = some true := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var Generator=function*(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(Generator,['@case 1'],newTarget);});assert.sameValue(getProtoCalled,false);" = some true := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncGenerator=async function*(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncGenerator,['\\u0040case 2'],newTarget);});assert.sameValue(getProtoCalled,false);" = some true := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = some true := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async\nfunction(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return\nnull;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,true);" = some false := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(EvalError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(Function,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'name',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()\n=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,[''],newTarget);});assert.sameValue(getProtoCalled,false);" = some false := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['x'],newTarget);});assert.sameValue(getProtoCalled,false);" = some false := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],null);});assert.sameValue(getProtoCalled,false);" = none := by kernel_rfl
example : inspect "var getProtoCalled=false; var newTarget=Object.defineProperty(function(){}.bind(),'prototype',{get(){getProtoCalled=true;return null;}});var AsyncFunction=async function(){}.constructor;assert.throws(SyntaxError,()=>{Reflect.construct(AsyncFunction,['@case 3'],newTarget);});assert.sameValue(getProtoCalled,false);0;" = none := by kernel_rfl

end JsProof.Test262.SmCompile.Tests

#print axioms JsProof.Test262.SmCompile.Kind
#print axioms JsProof.Test262.SmCompile.Kind.binding
#print axioms JsProof.Test262.SmCompile.Kind.capability
#print axioms JsProof.Test262.SmCompile.Kind.intrinsic
#print axioms JsProof.Test262.SmCompile.original
#print axioms JsProof.Test262.SmCompile.bound
#print axioms JsProof.Test262.SmCompile.getter
#print axioms JsProof.Test262.SmCompile.attributes
#print axioms JsProof.Test262.SmCompile.base
#print axioms JsProof.Test262.SmCompile.ctor
#print axioms JsProof.Test262.SmCompile.witness
#print axioms JsProof.Test262.SmCompile.args
#print axioms JsProof.Test262.SmCompile.arrayProto
#print axioms JsProof.Test262.SmCompile.wrapper
#print axioms JsProof.Test262.SmCompile.installed
#print axioms JsProof.Test262.SmCompile.inherited
#print axioms JsProof.Test262.SmCompile.bodyValue
#print axioms JsProof.Test262.SmCompile.frame
#print axioms JsProof.Test262.SmCompile.raw
#print axioms JsProof.Test262.SmCompile.defined
#print axioms JsProof.Test262.SmCompile.mark
#print axioms JsProof.Test262.SmCompile.hooks
#print axioms JsProof.Test262.SmCompile.setup
#print axioms JsProof.Test262.SmCompile.named
#print axioms JsProof.Test262.SmCompile.ready
#print axioms JsProof.Test262.SmCompile.resolves
#print axioms JsProof.Test262.SmCompile.enabled
#print axioms JsProof.Test262.SmCompile.ops
#print axioms JsProof.Test262.SmCompile.list
#print axioms JsProof.Test262.SmCompile.getter_effect
#print axioms JsProof.Test262.SmCompile.argument
#print axioms JsProof.Test262.SmCompile.convert
#print axioms JsProof.Test262.SmCompile.preparation
#print axioms JsProof.Test262.SmCompile.Grammar
#print axioms JsProof.Test262.SmCompile.grammar
#print axioms JsProof.Test262.SmCompile.wrapped
#print axioms JsProof.Test262.SmCompile.inspectBody
#print axioms JsProof.Test262.SmCompile.Body
#print axioms JsProof.Test262.SmCompile.inspect_iff
#print axioms JsProof.Test262.SmCompile.throwNative
#print axioms JsProof.Test262.SmCompile.Resume
#print axioms JsProof.Test262.SmCompile.finish
#print axioms JsProof.Test262.SmCompile.build
#print axioms JsProof.Test262.SmCompile.reflect
#print axioms JsProof.Test262.SmCompile.project
#print axioms JsProof.Test262.SmCompile.sequence
#print axioms JsProof.Test262.SmCompile.host_first
#print axioms JsProof.Test262.SmCompile.syntax_before_read
#print axioms JsProof.Test262.SmCompile.valid_reads
#print axioms JsProof.Test262.SmCompile.first_unit
#print axioms JsProof.Test262.SmCompile.caller_independent
#print axioms JsProof.Test262.SmCompile.syntaxWorld
#print axioms JsProof.Test262.SmCompile.thrown
#print axioms JsProof.Test262.SmCompile.invoked
#print axioms JsProof.Test262.SmCompile.catchSyntax
#print axioms JsProof.Test262.SmCompile.Caught
#print axioms JsProof.Test262.SmCompile.caught
#print axioms JsProof.Test262.SmCompile.distinct_host
#print axioms JsProof.Test262.SmCompile.no_get
#print axioms JsProof.Test262.SmCompile.constructor_not_literal
#print axioms JsProof.Test262.SmCompile.Witness
#print axioms JsProof.Test262.SmCompile.at_first
#print axioms JsProof.Test262.SmCompile.witness_iff
#print axioms JsProof.Test262.SmCompile.lex
#print axioms JsProof.Test262.SmCompile.Program
#print axioms JsProof.Test262.SmCompile.Decode.init
#print axioms JsProof.Test262.SmCompile.Decode.constructor
#print axioms JsProof.Test262.SmCompile.parse
#print axioms JsProof.Test262.SmCompile.approved
#print axioms JsProof.Test262.SmCompile.Runs
#print axioms JsProof.Test262.SmCompile.approved_iff
#print axioms JsProof.Test262.SmCompile.Pass
#print axioms JsProof.Test262.SmCompile.verified
#print axioms JsProof.Test262.SmCompile.Pass.replay
