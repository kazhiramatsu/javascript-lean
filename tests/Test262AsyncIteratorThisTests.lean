import Test262AsyncIteratorThis
import Test262Reflexivity

/-!
Short synthetic cases written independently of the upstream tests.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.AsyncIteratorThis.read
#print axioms JsProof.Test262.AsyncIteratorThis.runAll
#print axioms JsProof.Test262.AsyncIteratorThis.assemble
#print axioms JsProof.Test262.AsyncIteratorThis.Read.adjacent
#print axioms JsProof.Test262.AsyncIteratorThis.preserved
#print axioms JsProof.Test262.AsyncIteratorThis.strict
#print axioms JsProof.Test262.AsyncIteratorThis.omitted
#print axioms JsProof.Test262.AsyncIteratorThis.fresh
#print axioms JsProof.Test262.AsyncIteratorThis.revealed
#print axioms JsProof.Test262.AsyncIteratorThis.unboxed_original
#print axioms JsProof.Test262.AsyncIteratorThis.claim_iff
#print axioms JsProof.Test262.AsyncIteratorThis.confirmed
#print axioms JsProof.Test262.AsyncIteratorThis.mode_exact
#print axioms JsProof.Test262.AsyncIteratorThis.dispatched
#print axioms JsProof.Test262.AsyncIteratorThis.resumed
#print axioms JsProof.Test262.AsyncIteratorThis.applied_at
#print axioms JsProof.Test262.AsyncIteratorThis.checked_element
#print axioms JsProof.Test262.AsyncIteratorThis.run_iff
#print axioms JsProof.Test262.AsyncIteratorThis.passed_iff
#print axioms JsProof.Test262.AsyncIteratorThis.Segment.unique
#print axioms JsProof.Test262.AsyncIteratorThis.Segment.quiet
#print axioms JsProof.Test262.AsyncIteratorThis.Segment.each
#print axioms JsProof.Test262.AsyncIteratorThis.report
#print axioms JsProof.Test262.AsyncIteratorThis.sequence_iff
#print axioms JsProof.Test262.AsyncIteratorThis.visible
#print axioms JsProof.Test262.AsyncIteratorThis.enclosed
#print axioms JsProof.Test262.AsyncIteratorThis.start
#print axioms JsProof.Test262.AsyncIteratorThis.more
#print axioms JsProof.Test262.AsyncIteratorThis.pass

private def accepted (mode : Bool) (raw : List String) : Bool :=
  ((raw.mapM read).bind assemble).any (runAll mode)

theorem case_obj : accepted false ["asyncTest(async()=>{","const myThisValue={};","await Array.fromAsync([4],async function(){assert.sameValue(this,myThisValue);}, myThisValue);","});"] = true :=
  by kernel_rfl

theorem case_strict : accepted true ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(this,3.1416);}, 3.1416);","});"] = true :=
  by kernel_rfl

theorem case_sloppy : accepted false ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.notSameValue(this,42n);assert.sameValue(typeof this,'object')\nassert.sameValue(this.valueOf(),42n);}, 42n);","});"] = true :=
  by kernel_rfl

theorem case_token : accepted false ["asyncTest(async()=>{","const symbolThis=Symbol('s');","await Array.fromAsync([4],async function(){assert.sameValue(this.valueOf(),symbolThis);}, symbolThis);","});"] = true :=
  by kernel_rfl

theorem case_globalValue : accepted false ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(this,globalThis);});","});"] = true :=
  by kernel_rfl

theorem case_nullStrict : accepted true ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(this,null);}, null);","});"] = true :=
  by kernel_rfl

theorem case_wrongMode : accepted false ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(this,undefined);});","});"] = false :=
  by kernel_rfl

theorem case_typo : accepted false ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(this.valueOf(),true);}, false);","});"] = false :=
  by kernel_rfl

theorem case_unbound : accepted true ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(this,symbolThis);}, symbolThis);","});"] = false :=
  by kernel_rfl

theorem case_doubleDecl : accepted false ["asyncTest(async()=>{","const myThisValue={};","const myThisValue={};","await Array.fromAsync([4],async function(){assert.notSameValue(this,myThisValue);});","});"] = false :=
  by kernel_rfl

theorem case_asi : accepted false ["asyncTest(async()=>{","await Array.fromAsync([4],async function(){assert.sameValue(typeof this,'object') assert.sameValue(this.valueOf(),true);}, true);","});"] = false :=
  by kernel_rfl

theorem case_broken : accepted false ["asyncTest(async()=>{","await Array.fromAsync([4],async\nfunction(){assert.sameValue(this,globalThis);});","});"] = false :=
  by kernel_rfl
end JsProof.Test262.AsyncIteratorThis
