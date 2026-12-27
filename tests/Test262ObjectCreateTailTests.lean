import Test262ObjectCreateTail
import Test262Reflexivity

/-!
Unit controls for order, missing helper, line-sensitive syntax and
observable deletion by verifyProperty.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreateTail
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000

#print axioms JsProof.Test262.ObjectCreateTail.lexAll
#print axioms JsProof.Test262.ObjectCreateTail.parse
#print axioms JsProof.Test262.ObjectCreateTail.walk_iff
#print axioms JsProof.Test262.ObjectCreateTail.step_iff
#print axioms JsProof.Test262.ObjectCreateTail.execute_iff
#print axioms JsProof.Test262.ObjectCreateTail.run_iff
#print axioms JsProof.Test262.ObjectCreateTail.check_iff
#print axioms JsProof.Test262.ObjectCreateTail.buffer_address
#print axioms JsProof.Test262.ObjectCreateTail.pushed
#print axioms JsProof.Test262.ObjectCreateTail.strict_name
#print axioms JsProof.Test262.ObjectCreateTail.equal_read
#print axioms JsProof.Test262.ObjectCreateTail.iteration_read
#print axioms JsProof.Test262.ObjectCreateTail.Traversal.focus
#print axioms JsProof.Test262.ObjectCreateTail.Step.verified
#print axioms JsProof.Test262.ObjectCreateTail.Ran.focus
#print axioms JsProof.Test262.ObjectCreateTail.pass
#print axioms JsProof.Test262.ObjectCreateTail.Pass.calls

def accepted (helper : Bool) (src : String) : Bool :=
  match lexAll src with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helper)

example : accepted false "var src={};src.x={enumerable:true}; var a=[]; for(var k in src){if(src.hasOwnProperty(k)){a.push(k);}} var o=Object.create({},src);var j=0;for(var s in o){assert.sameValue(a[j++] !== s && o.hasOwnProperty(s),false);}assert.sameValue(j,1);" = true := by kernel_rfl
example : accepted true "var o=Object.create({},{x:{enumerable:true,configurable:true,value:7}});verifyProperty(o,\"x\",{enumerable:true,configurable:true});assert.sameValue(o.hasOwnProperty(\"x\"),false);" = true := by kernel_rfl
example : accepted false "var o=Object.create({},{x:{enumerable:true,configurable:true,value:7}});verifyProperty(o,\"x\",{enumerable:true,configurable:true});assert.sameValue(o.hasOwnProperty(\"x\"),false);" = false := by kernel_rfl
example : accepted true "var src={};src.x={enumerable:true}; var a=[]; for(var k in src){if(src.hasOwnProperty(k)){a.push(k);}} var o=Object.create({},src);var j=0;for(var s in o){assert.sameValue(a[j++] !== s && o.hasOwnProperty(s),false);}assert.sameValue(j,1);" = false := by kernel_rfl
example : accepted false "var src={};src.x={enumerable:true}; var a=[]; for(var k in src){if(src.hasOwnProperty(k)){a.push(k);}} var o=Object.create({},src);var j=0;for(var s in o){assert.sameValue(a[j++] ! == s && o.hasOwnProperty(s),false);}assert.sameValue(j,1);" = false := by kernel_rfl
example : accepted false "var src={};src.x={enumerable:true}; var a=[]; for(var k in src){if(src.hasOwnProperty(k)){a.push(k);}} var o=Object.create({},src);var j=0;for(var s in o){assert.sameValue(a[j\n++] !== s && o.hasOwnProperty(s),false);}assert.sameValue(j,1);" = false := by kernel_rfl
example : accepted false "var src={};src.x={enumerable:true};src.y={enumerable:true}; var a=[]; for(var k in src){if(src.hasOwnProperty(k)){a.push(k);}} var o=Object.create({},{y:src.y,x:src.x});var j=0;for(var s in o){assert.sameValue(a[j++] !== s && o.hasOwnProperty(s),false);}assert.sameValue(j,1);" = false := by kernel_rfl
example : accepted true "var o=Object.create({},{x:{enumerable:true,configurable:false,value:7}});verifyProperty(o,\"x\",{enumerable:true,configurable:true});assert.sameValue(o.hasOwnProperty(\"x\"),false);" = false := by kernel_rfl
example : accepted true "var o=Object.create({},{x:{enumerable:true,configurable:true,value:7}});verifyProperty(o,\"x\",{enumerable:true,configurable:true});assert.sameValue(o.hasOwnProperty(\"x\"),true);" = false := by kernel_rfl
end JsProof.Test262.ObjectCreateTail
