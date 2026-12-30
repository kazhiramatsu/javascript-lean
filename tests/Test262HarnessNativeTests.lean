import Test262HarnessNative
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.HarnessNative.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : accepts (GeneratorMeta.ascii "function bad []() { [native code] }") = false := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function get c(a = f(0)) /*x*/ { [native /*y*/ code] }") = true := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function [f[')']]() { [native code] } // end") = true := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function [f[')]]() { [native code] }") = false := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function/*/x(){[native code]}") = true := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function x(){[native code]} /*") = false := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function x(){[nativecode]}") = false := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function x(){[native code]} ;") = false := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function x(){[native code]} //z\n;") = false := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function x(){[native code]} //z") = true := by kernel_rfl
example : accepts (GeneratorMeta.ascii "function ((q) { [native code] }") = false := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = some true := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [non-native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = some false := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {[native code]} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = some false := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=false;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw\nnew Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)\n=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n  [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[`function set [${q}[\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[,].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});" = none := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should pass`);}});" = none := by kernel_rfl
example : inspect "[`function set [q[1][\"]\"]]() {\n [native code]\r\n}`].forEach((s)=>{try{validateNativeFunctionSource(s);}catch(unused){throw new Error(`${JSON.stringify(s)} should pass`);}});[\"function a() {} // unmatched\",].forEach((s)=>{let fail=false;try{validateNativeFunctionSource(s);fail=true;}catch(unused){}if(fail){throw new Error(`${JSON.stringify(s)} should fail`);}});extra();" = none := by kernel_rfl

end JsProof.Test262.HarnessNative.Tests

#print axioms JsProof.Test262.HarnessNative.Trivia
#print axioms JsProof.Test262.HarnessNative.newline
#print axioms JsProof.Test262.HarnessNative.spacing
#print axioms JsProof.Test262.HarnessNative.proceed
#print axioms JsProof.Test262.HarnessNative.trivia
#print axioms JsProof.Test262.HarnessNative.trivia_le
#print axioms JsProof.Test262.HarnessNative.quoted
#print axioms JsProof.Test262.HarnessNative.quote_lt
#print axioms JsProof.Test262.HarnessNative.cursor
#print axioms JsProof.Test262.HarnessNative.cursor_lt
#print axioms JsProof.Test262.HarnessNative.advance
#print axioms JsProof.Test262.HarnessNative.walk
#print axioms JsProof.Test262.HarnessNative.Match
#print axioms JsProof.Test262.HarnessNative.walked
#print axioms JsProof.Test262.HarnessNative.Match.replay
#print axioms JsProof.Test262.HarnessNative.stumble
#print axioms JsProof.Test262.HarnessNative.stumble_iff
#print axioms JsProof.Test262.HarnessNative.start
#print axioms JsProof.Test262.HarnessNative.rest
#print axioms JsProof.Test262.HarnessNative.name
#print axioms JsProof.Test262.HarnessNative.word
#print axioms JsProof.Test262.HarnessNative.symbol
#print axioms JsProof.Test262.HarnessNative.accessor
#print axioms JsProof.Test262.HarnessNative.finishKey
#print axioms JsProof.Test262.HarnessNative.consume
#print axioms JsProof.Test262.HarnessNative.entry
#print axioms JsProof.Test262.HarnessNative.KeyRead
#print axioms JsProof.Test262.HarnessNative.consume_iff
#print axioms JsProof.Test262.HarnessNative.Entry
#print axioms JsProof.Test262.HarnessNative.entry_iff
#print axioms JsProof.Test262.HarnessNative.suffix
#print axioms JsProof.Test262.HarnessNative.check
#print axioms JsProof.Test262.HarnessNative.Matched
#print axioms JsProof.Test262.HarnessNative.check_iff
#print axioms JsProof.Test262.HarnessNative.accepts
#print axioms JsProof.Test262.HarnessNative.accepts_iff
#print axioms JsProof.Test262.HarnessNative.witness
#print axioms JsProof.Test262.HarnessNative.Program
#print axioms JsProof.Test262.HarnessNative.Decode.template
#print axioms JsProof.Test262.HarnessNative.Decode.literal
#print axioms JsProof.Test262.HarnessNative.Decode.scan
#print axioms JsProof.Test262.HarnessNative.Decode.cells
#print axioms JsProof.Test262.HarnessNative.Decode.startBlock
#print axioms JsProof.Test262.HarnessNative.Decode.probe
#print axioms JsProof.Test262.HarnessNative.Decode.handler
#print axioms JsProof.Test262.HarnessNative.Decode.mismatch
#print axioms JsProof.Test262.HarnessNative.lex
#print axioms JsProof.Test262.HarnessNative.parse
#print axioms JsProof.Test262.HarnessNative.errorObject
#print axioms JsProof.Test262.HarnessNative.raise
#print axioms JsProof.Test262.HarnessNative.after
#print axioms JsProof.Test262.HarnessNative.body
#print axioms JsProof.Test262.HarnessNative.handler
#print axioms JsProof.Test262.HarnessNative.callback
#print axioms JsProof.Test262.HarnessNative.caught
#print axioms JsProof.Test262.HarnessNative.unexpected
#print axioms JsProof.Test262.HarnessNative.Agrees
#print axioms JsProof.Test262.HarnessNative.agrees_iff
#print axioms JsProof.Test262.HarnessNative.callback_iff
#print axioms JsProof.Test262.HarnessNative.Visits
#print axioms JsProof.Test262.HarnessNative.classified
#print axioms JsProof.Test262.HarnessNative.classified_iff
#print axioms JsProof.Test262.HarnessNative.Visits.member
#print axioms JsProof.Test262.HarnessNative.Visits.count
#print axioms JsProof.Test262.HarnessNative.Visits.unchanged
#print axioms JsProof.Test262.HarnessNative.disjoint
#print axioms JsProof.Test262.HarnessNative.admitted
#print axioms JsProof.Test262.HarnessNative.approved
#print axioms JsProof.Test262.HarnessNative.Runs
#print axioms JsProof.Test262.HarnessNative.approved_iff
#print axioms JsProof.Test262.HarnessNative.Runs.total
#print axioms JsProof.Test262.HarnessNative.Pass
#print axioms JsProof.Test262.HarnessNative.verified
#print axioms JsProof.Test262.HarnessNative.Pass.replay
