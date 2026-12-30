import Test262SmGenerated
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmGenerated.Tests

open JsProof.Values


def inspect (mode : Profile) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : (Program.loops [some .fixed,none] [.pair,.objectInit]).cost = 27 := by kernel_rfl
example : inspect .ordinary "function assertSyntaxError(code){assert.throws(SyntaxError,()=>{Function(code);},'Function:'+code);assert.throws(SyntaxError,()=>{eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,()=>{ieval(code);},'indirect eval:'+code);}assertSyntaxError(`({async async: 0})`);for(let decl of [\"const\"]){assertSyntaxError(`${decl} {async async: a} = {}`);assertSyntaxError(`${decl} {async async} = {}`);assertSyntaxError(`${decl} {async async, } = {}`);assertSyntaxError(`${decl} {async async = 0} = {}`);}" = some true := by kernel_rfl
example : inspect .ordinary "function assertSyntaxError(code){assert.throws(SyntaxError,function(){Function(code);},'Function:'+code);assert.throws(SyntaxError,function(){eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,function(){ieval(code);},'indirect eval:'+code);}assertSyntaxError(`void async function f() 0`);" = some true := by kernel_rfl
example : inspect .generator "var AsyncGenerator=async function*(){}.constructor;function assertSyntaxError(code){var functionCode=`async function* f() { ${code} }`;assert.throws(SyntaxError,()=>AsyncGenerator(code),'AsyncGenerator:'+code);assert.throws(SyntaxError,()=>eval(functionCode),'eval:'+functionCode);var ieval =eval;assert.throws(SyntaxError,()=>ieval(functionCode),'indirect eval:'+functionCode);}assertSyntaxError(`for await (;;) ;`);for(var decl of [\"let\"]){for(var head of [\"a\",\"[a]\"]){assertSyntaxError(`for await (${decl} ${head} ;;) ;`);assertSyntaxError(`for await (${decl} ${head} in null) ;`);}}" = some true := by kernel_rfl
example : inspect .ordinary "var AsyncGenerator=async function*(){}.constructor;function assertSyntaxError(code){var functionCode=`async function* f() { ${code} }`;assert.throws(SyntaxError,()=>AsyncGenerator(code),'AsyncGenerator:'+code);assert.throws(SyntaxError,()=>eval(functionCode),'eval:'+functionCode);var ieval =eval;assert.throws(SyntaxError,()=>ieval(functionCode),'indirect eval:'+functionCode);}assertSyntaxError(`for await (;;) ;`);for(var decl of [\"let\"]){for(var head of [\"a\",\"[a]\"]){assertSyntaxError(`for await (${decl} ${head} ;;) ;`);assertSyntaxError(`for await (${decl} ${head} in null) ;`);}}" = some false := by kernel_rfl
example : inspect .generator "function assertSyntaxError(code){assert.throws(SyntaxError,function(){Function(code);},'Function:'+code);assert.throws(SyntaxError,function(){eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,function(){ieval(code);},'indirect eval:'+code);}assertSyntaxError(`void async function f() 0`);" = some false := by kernel_rfl
example : inspect .ordinary "function assertSyntaxError(code){assert.throws(SyntaxError,()\n=>{Function(code);},'Function:'+code);assert.throws(SyntaxError,()=>{eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,()=>{ieval(code);},'indirect eval:'+code);}assertSyntaxError(`({async async: 0})`);for(let decl of [\"const\"]){assertSyntaxError(`${decl} {async async: a} = {}`);assertSyntaxError(`${decl} {async async} = {}`);assertSyntaxError(`${decl} {async async, } = {}`);assertSyntaxError(`${decl} {async async = 0} = {}`);}" = none := by kernel_rfl
example : inspect .ordinary "function assertSyntaxError(code){assert.throws(SyntaxError,()=>{Function(code);},'Function:'+code);assert.throws(SyntaxError,()=>{eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,()=>{ieval(code);},'indirect eval:'+code);}assertSyntaxError(`async function f() {}`);for(let decl of [\"const\"]){assertSyntaxError(`${decl} {async async: a} = {}`);assertSyntaxError(`${decl} {async async} = {}`);assertSyntaxError(`${decl} {async async, } = {}`);assertSyntaxError(`${decl} {async async = 0} = {}`);}" = some false := by kernel_rfl
example : inspect .generator "var AsyncGenerator=async function*(){}.constructor;function assertSyntaxError(code){var functionCode=`async function* f() { ${code} }`;assert.throws(SyntaxError,()=>AsyncGenerator(code),'AsyncGenerator:'+code);assert.throws(SyntaxError,()=>eval(functionCode),'eval:'+functionCode);var ieval =eval;assert.throws(SyntaxError,()=>ieval(functionCode),'indirect eval:'+functionCode);}assertSyntaxError(`for await (;;) ;`);for(var decl of [\"let\"]){for(var head of [\"a\",\"[a]\"]){assertSyntaxError(`for await (${decl} ${head} ;;) ;`);assertSyntaxError(`for await (${decl} ${head} of []) ;`);}}" = none := by kernel_rfl
example : inspect .generator "var AsyncGenerator=async\nfunction*(){}.constructor;function assertSyntaxError(code){var functionCode=`async function* f() { ${code} }`;assert.throws(SyntaxError,()=>AsyncGenerator(code),'AsyncGenerator:'+code);assert.throws(SyntaxError,()=>eval(functionCode),'eval:'+functionCode);var ieval =eval;assert.throws(SyntaxError,()=>ieval(functionCode),'indirect eval:'+functionCode);}assertSyntaxError(`for await (;;) ;`);for(var decl of [\"let\"]){for(var head of [\"a\",\"[a]\"]){assertSyntaxError(`for await (${decl} ${head} ;;) ;`);assertSyntaxError(`for await (${decl} ${head} in null) ;`);}}" = none := by kernel_rfl
example : inspect .generator "var AsyncGenerator=async function*(){}.constructor;function assertSyntaxError(code){var functionCode=`async function* f() { ${code} }`;assert.throws(SyntaxError,()=>AsyncGenerator(code),'AsyncGenerator:'+code);assert.throws(SyntaxError,()=>eval(functionCode),'eval:'+functionCode);var ieval =eval;assert.throws(SyntaxError,()=>ieval(functionCode),'indirect eval:'+functionCode);}assertSyntaxError(`for await (;;) ;`);for(var decl of [\"let\"]){for(var head of [\"a\",\"[a]\"]){assertSyntaxError(`for await (${decl} ${decl} ;;) ;`);assertSyntaxError(`for await (${decl} ${head} in null) ;`);}}" = none := by kernel_rfl
example : inspect .ordinary "function assertSyntaxError(code){assert.throws(SyntaxError,()=>{Function(code);},'Function:'+code);assert.throws(SyntaxError,()=>{eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,()=>{eval(code);},'indirect eval:'+code);}assertSyntaxError(`({async async: 0})`);for(let decl of [\"const\"]){assertSyntaxError(`${decl} {async async: a} = {}`);assertSyntaxError(`${decl} {async async} = {}`);assertSyntaxError(`${decl} {async async, } = {}`);assertSyntaxError(`${decl} {async async = 0} = {}`);}" = none := by kernel_rfl
example : inspect .ordinary "function assertSyntaxError(code){assert.throws(SyntaxError,function(){Function(code);},'Function:'+code);assert.throws(SyntaxError,function(){eval(code);},'eval:'+code);var ieval =eval;assert.throws(SyntaxError,function(){ieval(code);},'indirect eval:'+code);}assertSyntaxError(`void async function f() 0`);f();" = none := by kernel_rfl

end JsProof.Test262.SmGenerated.Tests

#print axioms JsProof.Test262.SmGenerated.Profile
#print axioms JsProof.Test262.SmGenerated.Decl
#print axioms JsProof.Test262.SmGenerated.Decl.unit
#print axioms JsProof.Test262.SmGenerated.Head
#print axioms JsProof.Test262.SmGenerated.Head.unit
#print axioms JsProof.Test262.SmGenerated.Edge
#print axioms JsProof.Test262.SmGenerated.Edge.part
#print axioms JsProof.Test262.SmGenerated.Edge.literal
#print axioms JsProof.Test262.SmGenerated.Form
#print axioms JsProof.Test262.SmGenerated.Form.head
#print axioms JsProof.Test262.SmGenerated.Clause
#print axioms JsProof.Test262.SmGenerated.Clause.suffix
#print axioms JsProof.Test262.SmGenerated.Fragment
#print axioms JsProof.Test262.SmGenerated.loopKey
#print axioms JsProof.Test262.SmGenerated.bindingTail
#print axioms JsProof.Test262.SmGenerated.Fragment.source
#print axioms JsProof.Test262.SmGenerated.Fragment.kind
#print axioms JsProof.Test262.SmGenerated.Fragment.script
#print axioms JsProof.Test262.SmGenerated.Mode
#print axioms JsProof.Test262.SmGenerated.Fragment.grammar
#print axioms JsProof.Test262.SmGenerated.envelope
#print axioms JsProof.Test262.SmGenerated.Invalid
#print axioms JsProof.Test262.SmGenerated.Fragment.bad
#print axioms JsProof.Test262.SmGenerated.syntax_failure
#print axioms JsProof.Test262.SmGenerated.rejects
#print axioms JsProof.Test262.SmGenerated.rejects_iff
#print axioms JsProof.Test262.SmGenerated.actual_source
#print axioms JsProof.Test262.SmGenerated.Triplet
#print axioms JsProof.Test262.SmGenerated.triplet_iff
#print axioms JsProof.Test262.SmGenerated.bindings
#print axioms JsProof.Test262.SmGenerated.pairs
#print axioms JsProof.Test262.SmGenerated.product
#print axioms JsProof.Test262.SmGenerated.declarations
#print axioms JsProof.Test262.SmGenerated.pair_count
#print axioms JsProof.Test262.SmGenerated.product_count
#print axioms JsProof.Test262.SmGenerated.binding_count
#print axioms JsProof.Test262.SmGenerated.Program
#print axioms JsProof.Test262.SmGenerated.Program.inputs
#print axioms JsProof.Test262.SmGenerated.Program.cost
#print axioms JsProof.Test262.SmGenerated.cost_eq
#print axioms JsProof.Test262.SmGenerated.Program.profile
#print axioms JsProof.Test262.SmGenerated.eligible
#print axioms JsProof.Test262.SmGenerated.RunsFrom
#print axioms JsProof.Test262.SmGenerated.runs_iff
#print axioms JsProof.Test262.SmGenerated.RunsFrom.steps
#print axioms JsProof.Test262.SmGenerated.RunsFrom.reached
#print axioms JsProof.Test262.SmGenerated.lex
#print axioms JsProof.Test262.SmGenerated.Decode.segment
#print axioms JsProof.Test262.SmGenerated.Decode.field
#print axioms JsProof.Test262.SmGenerated.Decode.helper
#print axioms JsProof.Test262.SmGenerated.Decode.alias
#print axioms JsProof.Test262.SmGenerated.Decode.Style
#print axioms JsProof.Test262.SmGenerated.Decode.check
#print axioms JsProof.Test262.SmGenerated.Decode.checks
#print axioms JsProof.Test262.SmGenerated.Decode.fragment
#print axioms JsProof.Test262.SmGenerated.Decode.invocation
#print axioms JsProof.Test262.SmGenerated.Decode.array
#print axioms JsProof.Test262.SmGenerated.Decode.decl
#print axioms JsProof.Test262.SmGenerated.Decode.optional
#print axioms JsProof.Test262.SmGenerated.Decode.head
#print axioms JsProof.Test262.SmGenerated.Decode.each
#print axioms JsProof.Test262.SmGenerated.Decode.binding
#print axioms JsProof.Test262.SmGenerated.Decode.decls
#print axioms JsProof.Test262.SmGenerated.Decode.samples
#print axioms JsProof.Test262.SmGenerated.Decode.ordinary
#print axioms JsProof.Test262.SmGenerated.Decode.loop
#print axioms JsProof.Test262.SmGenerated.Decode.generator
#print axioms JsProof.Test262.SmGenerated.parse
#print axioms JsProof.Test262.SmGenerated.approved
#print axioms JsProof.Test262.SmGenerated.Runs
#print axioms JsProof.Test262.SmGenerated.approved_iff
#print axioms JsProof.Test262.SmGenerated.Runs.tested
#print axioms JsProof.Test262.SmGenerated.Pass
#print axioms JsProof.Test262.SmGenerated.verified
#print axioms JsProof.Test262.SmGenerated.Pass.replay
