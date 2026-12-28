import Test262ComputedAsync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedAsync.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


theorem explicitRead :
    test "let o = {[async()=>{}]: 7}; assert.sameValue(o[String(async()=>{})], 7);" = true := by kernel_rfl
theorem setterResult :
    test "class C{ get [async()=>{}](){return 9;} set [async()=>{}](v){return 99;} }; let c = new C(); assert.sameValue(c[async()=>{}]=7,7);" = true := by kernel_rfl
theorem differentText :
    test "let o = {[async()=>{}]: 7}; assert.sameValue(o[async () => {}], 7);" = false := by kernel_rfl
theorem noBreakAfterAsync :
    test "let o = {[async\n()=>{}]: 7}; assert.sameValue(o[async\n()=>{}], 7);" = false := by kernel_rfl
theorem noBreakBeforeArrow :
    test "let o = {[async()\n=>{}]: 7}; assert.sameValue(o[async()\n=>{}], 7);" = false := by kernel_rfl
theorem noCalling :
    test "let o = {[async()=>{}]: 7}; assert.sameValue(o[(async()=>{})()], 7);" = false := by kernel_rfl
theorem setterReturnIgnored :
    test "class C{ get [async()=>{}](){return 9;} set [async()=>{}](v){return 99;} }; let c = new C(); assert.sameValue(c[async()=>{}]=7,99);" = false := by kernel_rfl


end JsProof.Test262.ComputedAsync.Tests

#print axioms JsProof.Test262.ComputedAsync.Input
#print axioms JsProof.Test262.ComputedAsync.Tokens
#print axioms JsProof.Test262.ComputedAsync.parts
#print axioms JsProof.Test262.ComputedAsync.capture
#print axioms JsProof.Test262.ComputedAsync.spelling
#print axioms JsProof.Test262.ComputedAsync.plain
#print axioms JsProof.Test262.ComputedAsync.token
#print axioms JsProof.Test262.ComputedAsync.arrow
#print axioms JsProof.Test262.ComputedAsync.after
#print axioms JsProof.Test262.ComputedAsync.scan
#print axioms JsProof.Test262.ComputedAsync.Scanned
#print axioms JsProof.Test262.ComputedAsync.scanned
#print axioms JsProof.Test262.ComputedAsync.lex
#print axioms JsProof.Test262.ComputedAsync.source
#print axioms JsProof.Test262.ComputedAsync.Program
#print axioms JsProof.Test262.ComputedAsync.asFunction
#print axioms JsProof.Test262.ComputedAsync.names
#print axioms JsProof.Test262.ComputedAsync.seen
#print axioms JsProof.Test262.ComputedAsync.declarations
#print axioms JsProof.Test262.ComputedAsync.reads
#print axioms JsProof.Test262.ComputedAsync.projected
#print axioms JsProof.Test262.ComputedAsync.parse
#print axioms JsProof.Test262.ComputedAsync.parse_iff
#print axioms JsProof.Test262.ComputedAsync.source_key
#print axioms JsProof.Test262.ComputedAsync.direct
#print axioms JsProof.Test262.ComputedAsync.check
#print axioms JsProof.Test262.ComputedAsync.Effects
#print axioms JsProof.Test262.ComputedAsync.check_iff
#print axioms JsProof.Test262.ComputedAsync.Pass
#print axioms JsProof.Test262.ComputedAsync.pass_both
#print axioms JsProof.Test262.ComputedAsync.replay
#print axioms JsProof.Test262.ComputedAsync.Pass.behavior
#print axioms JsProof.Test262.ComputedAsync.spelling_unique
#print axioms JsProof.Test262.ComputedAsync.Tests.explicitRead
#print axioms JsProof.Test262.ComputedAsync.Tests.setterResult
#print axioms JsProof.Test262.ComputedAsync.Tests.differentText
#print axioms JsProof.Test262.ComputedAsync.Tests.noBreakAfterAsync
#print axioms JsProof.Test262.ComputedAsync.Tests.noBreakBeforeArrow
#print axioms JsProof.Test262.ComputedAsync.Tests.noCalling
#print axioms JsProof.Test262.ComputedAsync.Tests.setterReturnIgnored
