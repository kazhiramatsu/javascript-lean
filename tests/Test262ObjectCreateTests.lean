import Test262ObjectCreateLoop
import Test262Reflexivity

/-!
Synthetic Script regressions. Check receiver writes, exceptions, source boundaries and declaration order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Creation.run
#print axioms JsProof.Objects.Creation.run_iff
#print axioms JsProof.Objects.Creation.read_kept
#print axioms JsProof.Objects.Creation.fetch_kept
#print axioms JsProof.Objects.Creation.converts_kept
#print axioms JsProof.Objects.Creation.selected_kept
#print axioms JsProof.Objects.Creation.collection_kept
#print axioms JsProof.Objects.Creation.apply_all
#print axioms JsProof.Objects.Creation.writes_private
#print axioms JsProof.Objects.Creation.Creates.result
#print axioms JsProof.Objects.Creation.Creates.before_writes
#print axioms JsProof.Objects.Creation.skipped
#print axioms JsProof.Objects.Creation.keys
#print axioms JsProof.Objects.Creation.Creates.completed
#print axioms JsProof.Test262.ObjectCreate.disjoint
#print axioms JsProof.Test262.ObjectCreate.lexAll
#print axioms JsProof.Test262.ObjectCreate.parse
#print axioms JsProof.Test262.ObjectCreate.register_kept
#print axioms JsProof.Test262.ObjectCreate.callback_frame
#print axioms JsProof.Test262.ObjectCreate.stable
#print axioms JsProof.Test262.ObjectCreate.created
#print axioms JsProof.Test262.ObjectCreate.evaluate_iff
#print axioms JsProof.Test262.ObjectCreate.phase_iff
#print axioms JsProof.Test262.ObjectCreate.step_iff
#print axioms JsProof.Test262.ObjectCreate.instantiate_iff
#print axioms JsProof.Test262.ObjectCreate.execute_iff
#print axioms JsProof.Test262.ObjectCreate.run_iff
#print axioms JsProof.Test262.ObjectCreate.check_iff
#print axioms JsProof.Test262.ObjectCreate.Prepared.unique
#print axioms JsProof.Test262.ObjectCreate.Ran.unique
#print axioms JsProof.Test262.ObjectCreate.Ran.focus
#print axioms JsProof.Test262.ObjectCreate.pass
#print axioms JsProof.Test262.ObjectCreate.Pass.calls
#print axioms JsProof.Test262.ObjectCreate.stored_nodes
#print axioms JsProof.Test262.ObjectCreate.Step.created
#print axioms JsProof.Test262.ObjectCreate.expected_iff
#print axioms JsProof.Test262.ObjectCreate.Step.failed
#print axioms JsProof.Test262.ObjectCreate.Step.definition
#print axioms JsProof.Test262.ObjectCreate.quiet_no_key
#print axioms JsProof.Test262.ObjectCreate.visible_iff
#print axioms JsProof.Test262.ObjectCreate.assign_lookup
#print axioms JsProof.Test262.ObjectCreate.watched_iff
#print axioms JsProof.Test262.ObjectCreate.visits_result
#print axioms JsProof.Test262.ObjectCreate.own_keys_visible
#print axioms JsProof.Test262.ObjectCreate.Step.enumerated

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "Object.create(null);" = true := by kernel_rfl
example : accepts "var saved=0;var proto={set:function(v){saved=v;}};var F=function(){};F.prototype=proto;var d=new F();var o=Object.create({},{x:d});o.x=42;assert.sameValue(saved,42);" = true := by kernel_rfl
example : accepts "var n=0; var d={}; Object.defineProperty(d,\"x\",{get:function(){if(0===n++){throw new RangeError();}else{return {};}},enumerable:true}); assert.throws(RangeError,function(){Object.create({},d);});assert.sameValue(n,1);" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.create({},{x:{get:0}});});" = true := by kernel_rfl
example : accepts "var hit=false;var o=Object.create({},{x:{enumerable:true}});for(var p in o){if(p==='x'){hit=true;}}assert(hit);" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var saved=0;var proto={set:function(v){saved=v;}};var F=function(){};F.prototype=proto;var d=new F();var o=Object.create({},{x:d});o.x=42;assert.sameValue(saved,0);" = false := by kernel_rfl
example : accepts "var n=0; var d={}; Object.defineProperty(d,\"x\",{get:function(){if(0===n++){throw new RangeError();}else{return {};}},enumerable:true}); assert.throws(TypeError,function(){Object.create({},d);});" = false := by kernel_rfl
example : accepts "var o=Object.create({},{x:{value:42}});assert.sameValue(o.x,43);" = false := by kernel_rfl
example : accepts "var hit=false;var o=Object.create({},{x:{}});for(var p in o){if(p==='x'){hit=true;}}assert(hit);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "Object.create({},{x:{get:function(){throw\nnew RangeError();}}});" = false := by kernel_rfl
example : accepts "Object.create({},{x:{value:1});" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var value=12;var o=Object.create({},{x:{value:value}});assert.sameValue(o.x,12);" = false := by kernel_rfl
example : accepts "var o=Object.create({},{x:{get:function(){return\n8;}}});assert.sameValue(o.x,undefined);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.create({},{x:this});});" = false := by kernel_rfl

end Tests
end JsProof.Test262.ObjectCreate
