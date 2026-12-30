import Test262SmAsyncEscape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmAsyncEscape.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

def classifyText (s : String) := parseText (GeneratorMeta.ascii s)
example : classifyText "async (y)=>{};" = some (.uses true (.arrow false true)) := by kernel_rfl
example : classifyText "as\\u0079nc (y)=>{};" = some (.uses false (.arrow false true)) := by kernel_rfl
example : classifyText "as\\u0079nc\n(y)=>{};" = none := by kernel_rfl
example : classifyText "async await=>1;" = some (.reserved false) := by kernel_rfl
example : classifyText "async aw\\u0061it=>1;" = some (.reserved true) := by kernel_rfl
example : classifyText "async aw\\u0061it\n=>1;" = none := by kernel_rfl
example : classifyText "async function x(){}" = none := by kernel_rfl
example : classifyText "\\u0061syncx function f(){}" = none := by kernel_rfl
example : checkPair (GeneratorMeta.ascii "({ ### x(){} })") = true := by kernel_rfl
example : checkPair (GeneratorMeta.ascii "({ ### x(){} })###") = false := by kernel_rfl
example : checkPair (GeneratorMeta.ascii "###\nfunction f(){}") = false := by kernel_rfl

example : inspect "function test(code){var unescaped=code.replace('###','async');var escaped=code.replace('###','\\\\u0061sync');assert.throws(SyntaxError,()=>eval(escaped));eval(unescaped);}\ntest('### x=>{};',eval);test('### function f(){}',eval);test('var x=### function f(){}',eval);test('var x=### (y)=>{}',eval);test('var x=### ()=>{}',eval);test('({ ### x(){} })',eval);\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nassert.throws(SyntaxError,()=>eval('async a\\\\u0077ait=>1;'));\nvar async=2;assert.sameValue(as\\u0079nc,2);\nvar obj={a\\u0073ync(){return 13;}};assert.sameValue(obj.async(),13);\nasync=function(){return 9;};var z=async(obj);assert.sameValue(z,9);\nvar w=async(obj)=>{};assert.sameValue(typeof w,'function');" = some true := by kernel_rfl
example : inspect "function test(code){var unescaped=code.replace('###','async');var escaped=code.replace('###','\\\\u0061sync');assert.throws(SyntaxError,()=>eval(escaped));eval(unescaped);}\ntest('### x=>{};',eval);\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nassert.throws(SyntaxError,()=>eval('async a\\\\u0077ait=>1;'));\nvar async=2;assert.sameValue(as\\u0079nc,2);\nvar obj={a\\u0073ync(){return 13;}};assert.sameValue(obj.async(),13);\nasync=function(){return 9;};var z=async(obj);assert.sameValue(z,10);\nvar w=async(obj)=>{};assert.sameValue(typeof w,'function');" = some false := by kernel_rfl
example : inspect "function test(code){var unescaped=code.replace('###','async');var escaped=code.replace('###','\\\\u0061sync');assert.throws(SyntaxError,()=>eval(escaped));eval(unescaped);}\ntest('### x=>{};',eval);\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nassert.throws(SyntaxError,()=>eval('async a\\\\u0077ait=>1;'));\nvar async=2;assert.sameValue(as\\u0079nc,2);\nvar obj={a\\u0073ync(){return\n13;}};assert.sameValue(obj.async(),13);\nasync=function(){return 9;};var z=async(obj);assert.sameValue(z,9);\nvar w=async(obj)=>{};assert.sameValue(typeof w,'function');" = none := by kernel_rfl
example : inspect "function test(code){var unescaped=code.replace('###','async');var escaped=code.replace('###','\\\\u0061sync');assert.throws(SyntaxError,()=>eval(escaped));eval(unescaped);}\ntest('### x=>{};',eval);\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nassert.throws(SyntaxError,()=>eval('async a\\\\u0077ait=>1;'));\nvar async=2;assert.sameValue(as\\u0079nc,2);\nvar obj={a\\u0073ync(){return 13;}};assert.sameValue(obj.async(),13);\nasync=function(){return 9;};var z=async(obj);assert.sameValue(z,9);\nvar w=async\n(obj)=>{};assert.sameValue(typeof w,'function');" = none := by kernel_rfl
example : inspect "function test(code){var unescaped=code.replace('###','async');var escaped=code.replace('###','\\\\u0061sync');assert.throws(SyntaxError,()=>eval(escaped));eval(unescaped);}\ntest('### x=>{};',eval);\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nvar async=2;assert.sameValue(as\\u0079nc,2);\nvar obj={a\\u0073ync(){return 13;}};assert.sameValue(obj.async(),13);\nasync=function(){return 9;};var z=async(obj);assert.sameValue(z,9);\nvar w=async(obj)=>{};assert.sameValue(typeof w,'function');" = some false := by kernel_rfl
example : inspect "function test(code){var unescaped=code.replace('###','async');var escaped=code.replace('###','\\\\u0061sync');assert.throws(SyntaxError,()=>eval(unescaped));eval(unescaped);}\ntest('### x=>{};',eval);\nassert.throws(SyntaxError,()=>eval('async await=>1;'));\nassert.throws(SyntaxError,()=>eval('async a\\\\u0077ait=>1;'));\nvar async=2;assert.sameValue(as\\u0079nc,2);\nvar obj={a\\u0073ync(){return 13;}};assert.sameValue(obj.async(),13);\nasync=function(){return 9;};var z=async(obj);assert.sameValue(z,9);\nvar w=async(obj)=>{};assert.sameValue(typeof w,'function');" = none := by kernel_rfl

end JsProof.Test262.SmAsyncEscape.Tests

#print axioms JsProof.Test262.SmAsyncEscape.word
#print axioms JsProof.Test262.SmAsyncEscape.token
#print axioms JsProof.Test262.SmAsyncEscape.tokenized
#print axioms JsProof.Test262.SmAsyncEscape.scan
#print axioms JsProof.Test262.SmAsyncEscape.Scanned
#print axioms JsProof.Test262.SmAsyncEscape.scanned
#print axioms JsProof.Test262.SmAsyncEscape.lex
#print axioms JsProof.Test262.SmAsyncEscape.covered
#print axioms JsProof.Test262.SmAsyncEscape.rescan
#print axioms JsProof.Test262.SmAsyncEscape.recovered
#print axioms JsProof.Test262.SmAsyncEscape.keyword
#print axioms JsProof.Test262.SmAsyncEscape.denotes
#print axioms JsProof.Test262.SmAsyncEscape.contextual
#print axioms JsProof.Test262.SmAsyncEscape.mark
#print axioms JsProof.Test262.SmAsyncEscape.raw
#print axioms JsProof.Test262.SmAsyncEscape.escaped
#print axioms JsProof.Test262.SmAsyncEscape.replace
#print axioms JsProof.Test262.SmAsyncEscape.replaced
#print axioms JsProof.Test262.SmAsyncEscape.Shape
#print axioms JsProof.Test262.SmAsyncEscape.Script
#print axioms JsProof.Test262.SmAsyncEscape.arrow
#print axioms JsProof.Test262.SmAsyncEscape.headed
#print axioms JsProof.Test262.SmAsyncEscape.use
#print axioms JsProof.Test262.SmAsyncEscape.classify
#print axioms JsProof.Test262.SmAsyncEscape.parseText
#print axioms JsProof.Test262.SmAsyncEscape.Parsed
#print axioms JsProof.Test262.SmAsyncEscape.parsed_iff
#print axioms JsProof.Test262.SmAsyncEscape.Fails
#print axioms JsProof.Test262.SmAsyncEscape.decode
#print axioms JsProof.Test262.SmAsyncEscape.failed_iff
#print axioms JsProof.Test262.SmAsyncEscape.allowed
#print axioms JsProof.Test262.SmAsyncEscape.unknown
#print axioms JsProof.Test262.SmAsyncEscape.checkPair
#print axioms JsProof.Test262.SmAsyncEscape.Paired
#print axioms JsProof.Test262.SmAsyncEscape.pair_iff
#print axioms JsProof.Test262.SmAsyncEscape.Shape.closure
#print axioms JsProof.Test262.SmAsyncEscape.Shape.slot
#print axioms JsProof.Test262.SmAsyncEscape.owner
#print axioms JsProof.Test262.SmAsyncEscape.Shape.install
#print axioms JsProof.Test262.SmAsyncEscape.Shape.result
#print axioms JsProof.Test262.SmAsyncEscape.engine
#print axioms JsProof.Test262.SmAsyncEscape.settings
#print axioms JsProof.Test262.SmAsyncEscape.unaffected
#print axioms JsProof.Test262.SmAsyncEscape.method_object
#print axioms JsProof.Test262.SmAsyncEscape.Rejection
#print axioms JsProof.Test262.SmAsyncEscape.rejected
#print axioms JsProof.Test262.SmAsyncEscape.Pair
#print axioms JsProof.Test262.SmAsyncEscape.escape_fails
#print axioms JsProof.Test262.SmAsyncEscape.pair_runs
#print axioms JsProof.Test262.SmAsyncEscape.Pair.retains
#print axioms JsProof.Test262.SmAsyncEscape.Series
#print axioms JsProof.Test262.SmAsyncEscape.series_iff
#print axioms JsProof.Test262.SmAsyncEscape.Series.retains
#print axioms JsProof.Test262.SmAsyncEscape.introHelper
#print axioms JsProof.Test262.SmAsyncEscape.sites
#print axioms JsProof.Test262.SmAsyncEscape.invalidCase
#print axioms JsProof.Test262.SmAsyncEscape.Endings
#print axioms JsProof.Test262.SmAsyncEscape.Program
#print axioms JsProof.Test262.SmAsyncEscape.returnValue
#print axioms JsProof.Test262.SmAsyncEscape.comparison
#print axioms JsProof.Test262.SmAsyncEscape.parseEnd
#print axioms JsProof.Test262.SmAsyncEscape.parse
#print axioms JsProof.Test262.SmAsyncEscape.Cells
#print axioms JsProof.Test262.SmAsyncEscape.Cells.root
#print axioms JsProof.Test262.SmAsyncEscape.Slot
#print axioms JsProof.Test262.SmAsyncEscape.Slot.name
#print axioms JsProof.Test262.SmAsyncEscape.Cells.get
#print axioms JsProof.Test262.SmAsyncEscape.Cells.assign
#print axioms JsProof.Test262.SmAsyncEscape.initial
#print axioms JsProof.Test262.SmAsyncEscape.Has
#print axioms JsProof.Test262.SmAsyncEscape.initialized
#print axioms JsProof.Test262.SmAsyncEscape.Cells.own
#print axioms JsProof.Test262.SmAsyncEscape.Has.read
#print axioms JsProof.Test262.SmAsyncEscape.update
#print axioms JsProof.Test262.SmAsyncEscape.Has.write
#print axioms JsProof.Test262.SmAsyncEscape.methodFn
#print axioms JsProof.Test262.SmAsyncEscape.arrowFn
#print axioms JsProof.Test262.SmAsyncEscape.receiver
#print axioms JsProof.Test262.SmAsyncEscape.pair
#print axioms JsProof.Test262.SmAsyncEscape.withMethod
#print axioms JsProof.Test262.SmAsyncEscape.ordinary
#print axioms JsProof.Test262.SmAsyncEscape.withFunction
#print axioms JsProof.Test262.SmAsyncEscape.Has.pair
#print axioms JsProof.Test262.SmAsyncEscape.cells_distinct
#print axioms JsProof.Test262.SmAsyncEscape.method_lookup
#print axioms JsProof.Test262.SmAsyncEscape.ordinary_lookup
#print axioms JsProof.Test262.SmAsyncEscape.arrow_lookup
#print axioms JsProof.Test262.SmAsyncEscape.Invoke
#print axioms JsProof.Test262.SmAsyncEscape.Endings.approved
#print axioms JsProof.Test262.SmAsyncEscape.Wrote
#print axioms JsProof.Test262.SmAsyncEscape.Observed
#print axioms JsProof.Test262.SmAsyncEscape.Tail
#print axioms JsProof.Test262.SmAsyncEscape.executes
#print axioms JsProof.Test262.SmAsyncEscape.approved
#print axioms JsProof.Test262.SmAsyncEscape.Finish
#print axioms JsProof.Test262.SmAsyncEscape.Runs
#print axioms JsProof.Test262.SmAsyncEscape.approved_iff
#print axioms JsProof.Test262.SmAsyncEscape.Series.visited
#print axioms JsProof.Test262.SmAsyncEscape.Pass
#print axioms JsProof.Test262.SmAsyncEscape.verified
#print axioms JsProof.Test262.SmAsyncEscape.Pass.replay
