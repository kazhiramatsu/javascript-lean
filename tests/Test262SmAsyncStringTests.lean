import Test262SmAsyncString
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmAsyncString.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
def piece (f : Form) (s : String) := ((lex s).toOption.bind (fun stream => extract f stream.tokens)).map Prod.fst
example : piece .method " /*lead*/ async foo(a,b,c){\r\nawait a;} /*after*/" = some (AsyncSourceText.units "async foo(a,b,c){\r\nawait a;}") := by kernel_rfl
example : piece .block "async (a,b,c)\n=>{await a;}" = none := by kernel_rfl
example : piece .expression "async\nfunction(a,b,c){await a;}" = none := by kernel_rfl
example : piece .concise "async (a,b,c)=>await a /*after*/" = some (AsyncSourceText.units "async (a,b,c)=>await a") := by kernel_rfl
example : piece .declaration "async function f1(a,b,c){ await b; }" = none := by kernel_rfl
example : inspect "async function /*keep*/ f1(a,b,c){await a;}\nassert.sameValue(f1.toString(),\"async function /*keep*/ f1(a,b,c){await a;}\");assert.sameValue(async function(a,b,c){await a;}.toString(),\"async function(a,b,c){await a;}\");assert.sameValue((async (a,b,c)=>await a).toString(),\"async (a,b,c)=>await a\");assert.sameValue((async (a,b,c)=>{await a;}).toString(),\"async (a,b,c)=>{await a;}\");assert.sameValue({ async foo(a,b,c){await a;} }.foo.toString(),\"async foo(a,b,c){await a;}\");" = some true := by kernel_rfl
example : inspect "async function /*other*/ f1(a,b,c){await a;}\nassert.sameValue(f1.toString(),\"async function /*keep*/ f1(a,b,c){await a;}\");assert.sameValue(async function(a,b,c){await a;}.toString(),\"async function(a,b,c){await a;}\");assert.sameValue((async (a,b,c)=>await a).toString(),\"async (a,b,c)=>await a\");assert.sameValue((async (a,b,c)=>{await a;}).toString(),\"async (a,b,c)=>{await a;}\");assert.sameValue({ async foo(a,b,c){await a;} }.foo.toString(),\"async foo(a,b,c){await a;}\");" = some false := by kernel_rfl
example : inspect "async function /*keep*/ f1(a,b,c){await a;}\nassert.sameValue(f1.toString(),\"async function /*keep*/ f1(a,b,c){await a;}\");assert.sameValue(async function(a,b,c){await a;}.toString(),\"async function(a,b,c){await a;}\");assert.sameValue((async (a,b,c)=>await a).toString(),\"(async (a,b,c)=>await a)\");assert.sameValue((async (a,b,c)=>{await a;}).toString(),\"async (a,b,c)=>{await a;}\");assert.sameValue({ async foo(a,b,c){await a;} }.foo.toString(),\"async foo(a,b,c){await a;}\");" = some false := by kernel_rfl
example : inspect "async function /*keep*/ f1(a,b,c){await a;}\nassert.sameValue(f1.toString(),\"async function /*keep*/ f1(a,b,c){await a;}\");assert.sameValue(async function(a,b,c){await a;}.toString(),\"async function(a,b,c){await a;}\");assert.sameValue((async (a,b,c)=>await a).toString(),\"async (a,b,c)=>await a\");assert.sameValue((async (a,b,c)=>{await a;}).toString(),\"async (a,b,c)=>{await a;}\");assert.sameValue({ async foo(a,b,c){await a;} }.bar.toString(),\"async foo(a,b,c){await a;}\");" = none := by kernel_rfl
example : inspect "async function /*keep*/ f1(a,b,c){await a;}\nassert.sameValue(f1.toString(1),\"async function /*keep*/ f1(a,b,c){await a;}\");assert.sameValue(async function(a,b,c){await a;}.toString(),\"async function(a,b,c){await a;}\");assert.sameValue((async (a,b,c)=>await a).toString(),\"async (a,b,c)=>await a\");assert.sameValue((async (a,b,c)=>{await a;}).toString(),\"async (a,b,c)=>{await a;}\");assert.sameValue({ async foo(a,b,c){await a;} }.foo.toString(),\"async foo(a,b,c){await a;}\");" = none := by kernel_rfl

end JsProof.Test262.SmAsyncString.Tests

#print axioms JsProof.Test262.SmAsyncString.lex
#print axioms JsProof.Test262.SmAsyncString.Form
#print axioms JsProof.Test262.SmAsyncString.Form.title
#print axioms JsProof.Test262.SmAsyncString.Form.head
#print axioms JsProof.Test262.SmAsyncString.params
#print axioms JsProof.Test262.SmAsyncString.braced
#print axioms JsProof.Test262.SmAsyncString.consume
#print axioms JsProof.Test262.SmAsyncString.extract
#print axioms JsProof.Test262.SmAsyncString.extracted
#print axioms JsProof.Test262.SmAsyncString.Query
#print axioms JsProof.Test262.SmAsyncString.Program
#print axioms JsProof.Test262.SmAsyncString.assertion
#print axioms JsProof.Test262.SmAsyncString.leading
#print axioms JsProof.Test262.SmAsyncString.through
#print axioms JsProof.Test262.SmAsyncString.query
#print axioms JsProof.Test262.SmAsyncString.sequence
#print axioms JsProof.Test262.SmAsyncString.forms
#print axioms JsProof.Test262.SmAsyncString.parse
#print axioms JsProof.Test262.SmAsyncString.Captured
#print axioms JsProof.Test262.SmAsyncString.sequence.captured
#print axioms JsProof.Test262.SmAsyncString.display
#print axioms JsProof.Test262.SmAsyncString.intrinsic
#print axioms JsProof.Test262.SmAsyncString.base
#print axioms JsProof.Test262.SmAsyncString.initial
#print axioms JsProof.Test262.SmAsyncString.Ready
#print axioms JsProof.Test262.SmAsyncString.installed
#print axioms JsProof.Test262.SmAsyncString.Ready.next
#print axioms JsProof.Test262.SmAsyncString.address
#print axioms JsProof.Test262.SmAsyncString.Query.definition
#print axioms JsProof.Test262.SmAsyncString.Query.source
#print axioms JsProof.Test262.SmAsyncString.Query.fnObject
#print axioms JsProof.Test262.SmAsyncString.holder
#print axioms JsProof.Test262.SmAsyncString.Query.frame
#print axioms JsProof.Test262.SmAsyncString.Query.next
#print axioms JsProof.Test262.SmAsyncString.Query.id
#print axioms JsProof.Test262.SmAsyncString.Query.lookup
#print axioms JsProof.Test262.SmAsyncString.Query.getMethod
#print axioms JsProof.Test262.SmAsyncString.Ready.after
#print axioms JsProof.Test262.SmAsyncString.Ready.lookup
#print axioms JsProof.Test262.SmAsyncString.reflect
#print axioms JsProof.Test262.SmAsyncString.hidden_source
#print axioms JsProof.Test262.SmAsyncString.exact_iff
#print axioms JsProof.Test262.SmAsyncString.Observed
#print axioms JsProof.Test262.SmAsyncString.observed_iff
#print axioms JsProof.Test262.SmAsyncString.Observed.units
#print axioms JsProof.Test262.SmAsyncString.Sequence
#print axioms JsProof.Test262.SmAsyncString.Query.ok
#print axioms JsProof.Test262.SmAsyncString.sequence_iff
#print axioms JsProof.Test262.SmAsyncString.Sequence.site
#print axioms JsProof.Test262.SmAsyncString.approved
#print axioms JsProof.Test262.SmAsyncString.Runs
#print axioms JsProof.Test262.SmAsyncString.approved_iff
#print axioms JsProof.Test262.SmAsyncString.Pass
#print axioms JsProof.Test262.SmAsyncString.verified
#print axioms JsProof.Test262.SmAsyncString.Pass.replay
#print axioms JsProof.Test262.SmAsyncString.Pass.unitwise
