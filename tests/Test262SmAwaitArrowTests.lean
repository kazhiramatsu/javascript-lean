import Test262SmAwaitArrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmAwaitArrow.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def inner (s : String) := (expression (GeneratorMeta.ascii s)).map Expr.forces
def signature (s : String) := ((lex s).toOption.bind parse).map count
def outer (s : String) := (lex s).toOption.bind (template (GeneratorMeta.ascii "x = ") [])

example : signature "var ieval=eval;var AsyncFunction=async function(){}.constructor;var functionContext={Function:{constructor:Function,toSourceBody:code=>`function f() { ${code} }`,toSourceParameter:code=>`function f(x = ${code}) { }`,},AsyncFunction:{constructor:AsyncFunction,toSourceBody:code=>`async function f() { ${code} }`,toSourceParameter:code=>`async function f(x = ${code}) { }`,},};function assertSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);assert.throws(SyntaxError,()=>{constructor(code);},constructor.name+':'+code);assert.throws(SyntaxError,()=>{constructor(`x = ${code}`,'');},constructor.name+':'+code);assert.throws(SyntaxError,()=>{eval(body);}, 'eval:'+body);assert.throws(SyntaxError,()=>{ieval(body);},'indirect eval:'+body);assert.throws(SyntaxError,()=>{eval(parameter);}, 'eval:'+parameter);assert.throws(SyntaxError,()=>{ieval(parameter);},'indirect eval:'+parameter);}function assertNoSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);constructor(code);constructor(`x = ${code}`,'');eval(body);ieval(body);eval(parameter);ieval(parameter);}function assertSyntaxErrorAsync(code){assertNoSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}function assertSyntaxErrorBoth(code){assertSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}assertSyntaxErrorBoth('async(a = async(b = await/r/g) => {}) => {}');assertSyntaxErrorAsync('(...await) => {}');assertSyntaxErrorBoth('(a = async(...await) => {}) => {}');assertSyntaxErrorAsync('(a = (b, ...await) => {}) => {}');assertSyntaxErrorAsync('(a = await/r/g) => {}');" = some (18,42) := by kernel_rfl
example : inner "(a = await/r/g) => {}" = some false := by kernel_rfl
example : inner "(a = async(b, ...await) => {}) => {}" = some true := by kernel_rfl
example : inner "async (...await) => {}" = none := by kernel_rfl
example : inner "(a = await/r/g) => {};sideEffect()" = none := by kernel_rfl
example : inner "(a = await/r/g)\n=> {}" = none := by kernel_rfl
example : inner "(a = await//r/g) => {}" = none := by kernel_rfl
example : inner "(a = (a = await/r/g) => {}) => {}" = none := by kernel_rfl
example : inner "(...await) => {return 1;}" = none := by kernel_rfl
example : outer "`x = ${code}`" = some [] := by kernel_rfl
example : outer "`x = ${other}`" = none := by kernel_rfl
example : outer "`x += ${code}`" = none := by kernel_rfl
example : outer "`x = ${code}ignored`" = none := by kernel_rfl

example : inspect "var ieval=eval;var AsyncFunction=async function(){}.constructor;var functionContext={Function:{constructor:Function,toSourceBody:code=>`function f() { ${code} }`,toSourceParameter:code=>`function f(x = ${code}) { }`,},AsyncFunction:{constructor:AsyncFunction,toSourceBody:code=>`async function f() { ${code} }`,toSourceParameter:code=>`async function f(x = ${code}) { }`,},};function assertSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);assert.throws(SyntaxError,()=>{constructor(code);},constructor.name+':'+code);assert.throws(SyntaxError,()=>{constructor(`x = ${code}`,'');},constructor.name+':'+code);assert.throws(SyntaxError,()=>{eval(body);}, 'eval:'+body);assert.throws(SyntaxError,()=>{ieval(body);},'indirect eval:'+body);assert.throws(SyntaxError,()=>{eval(parameter);}, 'eval:'+parameter);assert.throws(SyntaxError,()=>{ieval(parameter);},'indirect eval:'+parameter);}function assertNoSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);constructor(code);constructor(`x = ${code}`,'');eval(body);ieval(body);eval(parameter);ieval(parameter);}function assertSyntaxErrorAsync(code){assertNoSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}function assertSyntaxErrorBoth(code){assertSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}assertSyntaxErrorBoth('async(a = async(b = await/r/g) => {}) => {}');assertSyntaxErrorAsync('(...await) => {}');assertSyntaxErrorBoth('(a = async(...await) => {}) => {}');assertSyntaxErrorAsync('(a = (b, ...await) => {}) => {}');assertSyntaxErrorAsync('(a = await/r/g) => {}');" = some true := by kernel_rfl
example : inspect "var ieval=eval;var AsyncFunction=async function(){}.constructor;var functionContext={Function:{constructor:Function,toSourceBody:code=>`function f() { ${code} }`,toSourceParameter:code=>`function f(x = ${code}) { }`,},AsyncFunction:{constructor:AsyncFunction,toSourceBody:code=>`async function f() { ${code} }`,toSourceParameter:code=>`async function f(x = ${code}) { }`,},};function assertSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);assert.throws(SyntaxError,()=>{constructor(code);},constructor.name+':'+code);assert.throws(SyntaxError,()=>{constructor(`x = ${code}`,'');},constructor.name+':'+code);assert.throws(SyntaxError,()=>{eval(body);}, 'eval:'+body);assert.throws(SyntaxError,()=>{ieval(body);},'indirect eval:'+body);assert.throws(SyntaxError,()=>{eval(parameter);}, 'eval:'+parameter);assert.throws(SyntaxError,()=>{ieval(parameter);},'indirect eval:'+parameter);}function assertNoSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);constructor(code);constructor(`x = ${code}`,'');eval(body);ieval(body);eval(parameter);ieval(parameter);}function assertSyntaxErrorAsync(code){assertNoSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}function assertSyntaxErrorBoth(code){assertSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}assertSyntaxErrorBoth('(...await) => {}');" = some false := by kernel_rfl
example : inspect "var ieval=eval;var AsyncFunction=async function(){}.constructor;var functionContext={Function:{constructor:Function,toSourceBody:code=>`function f() { ${code} }`,toSourceParameter:code=>`function f(x = ${code}) { }`,},AsyncFunction:{constructor:AsyncFunction,toSourceBody:code=>`async function f() { ${code} }`,toSourceParameter:code=>`async function f(x = ${code}) { }`,},};function assertSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);assert.throws(SyntaxError,()=>{constructor(code);},constructor.name+':'+code);assert.throws(SyntaxError,()=>{constructor(`x = ${code}`,'');},constructor.name+':'+code);assert.throws(SyntaxError,()=>{eval(body);}, 'eval:'+body);assert.throws(SyntaxError,()=>{ieval(body);},'indirect eval:'+body);assert.throws(SyntaxError,()=>{eval(parameter);}, 'eval:'+parameter);assert.throws(SyntaxError,()=>{ieval(parameter);},'indirect eval:'+parameter);}function assertNoSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);constructor(code);constructor(`x = ${code}`,'');eval(body);ieval(body);eval(parameter);ieval(parameter);}function assertSyntaxErrorAsync(code){assertNoSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}function assertSyntaxErrorBoth(code){assertSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}assertSyntaxErrorAsync('async(a = await/r/g) => {}');" = some false := by kernel_rfl
example : inspect "var ieval=eval;var AsyncFunction=async function(){}.constructor;var functionContext={Function:{constructor:Function,toSourceBody:code=>`function f() { ${code} }`,toSourceParameter:code=>`function f(x = ${code}) { }`,},AsyncFunction:{constructor:AsyncFunction,toSourceBody:code=>`async function f() { ${code} }`,toSourceParameter:code=>`async function f(x = ${code}) { }`,},};function assertSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);assert.throws(SyntaxError,()=>{constructor(code);},constructor.name+':'+code);assert.throws(SyntaxError,()=>{constructor(`x = ${code}`,'');},constructor.name+':'+code);assert.throws(SyntaxError,()=>{eval(body);}, 'eval:'+body);assert.throws(SyntaxError,()=>{ieval(body);},'indirect eval:'+body);assert.throws(SyntaxError,()=>{eval(parameter);}, 'eval:'+parameter);assert.throws(SyntaxError,()=>{eval(parameter);},'indirect eval:'+parameter);}function assertNoSyntaxError(kind,code){var{constructor,toSourceBody,toSourceParameter}=functionContext[kind];var body=toSourceBody(code);var parameter=toSourceParameter(code);constructor(code);constructor(`x = ${code}`,'');eval(body);ieval(body);eval(parameter);ieval(parameter);}function assertSyntaxErrorAsync(code){assertNoSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}function assertSyntaxErrorBoth(code){assertSyntaxError('Function',code);assertSyntaxError('AsyncFunction',code);}assertSyntaxErrorAsync('(...await) => {}');" = none := by kernel_rfl

end JsProof.Test262.SmAwaitArrow.Tests

#print axioms JsProof.Test262.SmAwaitArrow.Expr
#print axioms JsProof.Test262.SmAwaitArrow.opening
#print axioms JsProof.Test262.SmAwaitArrow.name
#print axioms JsProof.Test262.SmAwaitArrow.Expr.text
#print axioms JsProof.Test262.SmAwaitArrow.arrowFlavor
#print axioms JsProof.Test262.SmAwaitArrow.Expr.tree
#print axioms JsProof.Test262.SmAwaitArrow.Expr.forces
#print axioms JsProof.Test262.SmAwaitArrow.Expr.parameter
#print axioms JsProof.Test262.SmAwaitArrow.Expr.criterion
#print axioms JsProof.Test262.SmAwaitArrow.finishArrow
#print axioms JsProof.Test262.SmAwaitArrow.arrow
#print axioms JsProof.Test262.SmAwaitArrow.expression
#print axioms JsProof.Test262.SmAwaitArrow.original
#print axioms JsProof.Test262.SmAwaitArrow.before
#print axioms JsProof.Test262.SmAwaitArrow.after
#print axioms JsProof.Test262.SmAwaitArrow.scriptText
#print axioms JsProof.Test262.SmAwaitArrow.kind
#print axioms JsProof.Test262.SmAwaitArrow.wrapper
#print axioms JsProof.Test262.SmAwaitArrow.valid
#print axioms JsProof.Test262.SmAwaitArrow.lex
#print axioms JsProof.Test262.SmAwaitArrow.template
#print axioms JsProof.Test262.SmAwaitArrow.context
#print axioms JsProof.Test262.SmAwaitArrow.globals
#print axioms JsProof.Test262.SmAwaitArrow.Method
#print axioms JsProof.Test262.SmAwaitArrow.Job
#print axioms JsProof.Test262.SmAwaitArrow.order
#print axioms JsProof.Test262.SmAwaitArrow.Job.var
#print axioms JsProof.Test262.SmAwaitArrow.Job.action
#print axioms JsProof.Test262.SmAwaitArrow.Job.message
#print axioms JsProof.Test262.SmAwaitArrow.Job.call
#print axioms JsProof.Test262.SmAwaitArrow.helper
#print axioms JsProof.Test262.SmAwaitArrow.dispatch
#print axioms JsProof.Test262.SmAwaitArrow.implementation
#print axioms JsProof.Test262.SmAwaitArrow.assertion
#print axioms JsProof.Test262.SmAwaitArrow.invoke
#print axioms JsProof.Test262.SmAwaitArrow.Request
#print axioms JsProof.Test262.SmAwaitArrow.Program
#print axioms JsProof.Test262.SmAwaitArrow.calls
#print axioms JsProof.Test262.SmAwaitArrow.parse
#print axioms JsProof.Test262.SmAwaitArrow.args
#print axioms JsProof.Test262.SmAwaitArrow.source
#print axioms JsProof.Test262.SmAwaitArrow.prepared
#print axioms JsProof.Test262.SmAwaitArrow.anonymous
#print axioms JsProof.Test262.SmAwaitArrow.create
#print axioms JsProof.Test262.SmAwaitArrow.Request.normal
#print axioms JsProof.Test262.SmAwaitArrow.Created
#print axioms JsProof.Test262.SmAwaitArrow.created_iff
#print axioms JsProof.Test262.SmAwaitArrow.decoder
#print axioms JsProof.Test262.SmAwaitArrow.decoder_iff
#print axioms JsProof.Test262.SmAwaitArrow.request
#print axioms JsProof.Test262.SmAwaitArrow.decodes
#print axioms JsProof.Test262.SmAwaitArrow.Job.site
#print axioms JsProof.Test262.SmAwaitArrow.Job.advance
#print axioms JsProof.Test262.SmAwaitArrow.Job.Tried
#print axioms JsProof.Test262.SmAwaitArrow.tried_iff
#print axioms JsProof.Test262.SmAwaitArrow.Job.after
#print axioms JsProof.Test262.SmAwaitArrow.Job.size
#print axioms JsProof.Test262.SmAwaitArrow.Job.global
#print axioms JsProof.Test262.SmAwaitArrow.Request.matches
#print axioms JsProof.Test262.SmAwaitArrow.Sequence
#print axioms JsProof.Test262.SmAwaitArrow.sequence
#print axioms JsProof.Test262.SmAwaitArrow.Sequence.complete
#print axioms JsProof.Test262.SmAwaitArrow.Sequence.each
#print axioms JsProof.Test262.SmAwaitArrow.Sequence.judged
#print axioms JsProof.Test262.SmAwaitArrow.Sequence.failure
#print axioms JsProof.Test262.SmAwaitArrow.Sequence.latest
#print axioms JsProof.Test262.SmAwaitArrow.Round
#print axioms JsProof.Test262.SmAwaitArrow.round_iff
#print axioms JsProof.Test262.SmAwaitArrow.writeBack
#print axioms JsProof.Test262.SmAwaitArrow.Round.after
#print axioms JsProof.Test262.SmAwaitArrow.RunsFrom
#print axioms JsProof.Test262.SmAwaitArrow.runs_iff
#print axioms JsProof.Test262.SmAwaitArrow.lastFunction
#print axioms JsProof.Test262.SmAwaitArrow.RunsFrom.after
#print axioms JsProof.Test262.SmAwaitArrow.RunsFrom.atRequest
#print axioms JsProof.Test262.SmAwaitArrow.RunsFrom.atSite
#print axioms JsProof.Test262.SmAwaitArrow.Totals
#print axioms JsProof.Test262.SmAwaitArrow.count
#print axioms JsProof.Test262.SmAwaitArrow.RunsFrom.counted
#print axioms JsProof.Test262.SmAwaitArrow.approved
#print axioms JsProof.Test262.SmAwaitArrow.Runs
#print axioms JsProof.Test262.SmAwaitArrow.approved_iff
#print axioms JsProof.Test262.SmAwaitArrow.Pass
#print axioms JsProof.Test262.SmAwaitArrow.verified
#print axioms JsProof.Test262.SmAwaitArrow.Pass.replay
