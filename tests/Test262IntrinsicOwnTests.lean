import Test262IntrinsicOwnWitness
import Test262Reflexivity

/-!
Synthetic Script regressions. Check integrity of slot selection, alias declarations, descriptor publication and observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntrinsicOwn
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IntrinsicOwn.lexAll
#print axioms JsProof.Test262.IntrinsicOwn.parse
#print axioms JsProof.Test262.IntrinsicOwn.Program.check
#print axioms JsProof.Test262.IntrinsicOwn.Program.origin
#print axioms JsProof.Test262.IntrinsicOwn.Read.root
#print axioms JsProof.Test262.IntrinsicOwn.Read.query
#print axioms JsProof.Test262.IntrinsicOwn.Read.operands
#print axioms JsProof.Test262.IntrinsicOwn.Read.assertions
#print axioms JsProof.Test262.IntrinsicOwn.methodAt
#print axioms JsProof.Test262.IntrinsicOwn.lookup
#print axioms JsProof.Test262.IntrinsicOwn.supplement
#print axioms JsProof.Test262.IntrinsicOwn.Origin.shape
#print axioms JsProof.Test262.IntrinsicOwn.materialize
#print axioms JsProof.Test262.IntrinsicOwn.getOwnDescriptor
#print axioms JsProof.Test262.IntrinsicOwn.Program.Executes
#print axioms JsProof.Test262.IntrinsicOwn.Assertion.check
#print axioms JsProof.Test262.IntrinsicOwn.Shape.sample_matches
#print axioms JsProof.Test262.IntrinsicOwn.method_registered
#print axioms JsProof.Test262.IntrinsicOwn.method_shape
#print axioms JsProof.Test262.IntrinsicOwn.constant_shape
#print axioms JsProof.Test262.IntrinsicOwn.by_method
#print axioms JsProof.Test262.IntrinsicOwn.same_site
#print axioms JsProof.Test262.IntrinsicOwn.materialized
#print axioms JsProof.Test262.IntrinsicOwn.ordered
#print axioms JsProof.Test262.IntrinsicOwn.missing
#print axioms JsProof.Test262.IntrinsicOwn.created
#print axioms JsProof.Test262.IntrinsicOwn.returned
#print axioms JsProof.Test262.IntrinsicOwn.Fresh.distinct
#print axioms JsProof.Test262.IntrinsicOwn.reads
#print axioms JsProof.Test262.IntrinsicOwn.Fresh.read
#print axioms JsProof.Test262.IntrinsicOwn.Fresh.present
#print axioms JsProof.Test262.IntrinsicOwn.HasSlot.read
#print axioms JsProof.Test262.IntrinsicOwn.HasSlot.after_alloc
#print axioms JsProof.Test262.IntrinsicOwn.publish
#print axioms JsProof.Test262.IntrinsicOwn.alias_binding
#print axioms JsProof.Test262.IntrinsicOwn.Available.post
#print axioms JsProof.Test262.IntrinsicOwn.Assertion.parametric
#print axioms JsProof.Test262.IntrinsicOwn.member
#print axioms JsProof.Test262.IntrinsicOwn.Assertion.observed
#print axioms JsProof.Test262.IntrinsicOwn.observed
#print axioms JsProof.Test262.IntrinsicOwn.check_iff
#print axioms JsProof.Test262.IntrinsicOwn.executes
#print axioms JsProof.Test262.IntrinsicOwn.Program.Approved.success
#print axioms JsProof.Test262.IntrinsicOwn.pass
#print axioms JsProof.Test262.IntrinsicOwn.Program.layout_slot
#print axioms JsProof.Test262.IntrinsicOwn.declared_object
#print axioms JsProof.Test262.IntrinsicOwn.inhabited
#print axioms JsProof.Test262.IntrinsicOwn.Program.Success.realized

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "var d=Object.getOwnPropertyDescriptor(Date.prototype,'setMonth');assert.sameValue(d.value,Date.prototype.setMonth);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Number,'prototype');assert.sameValue(d.value,Number.prototype);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.writable,false);assert.sameValue(d.hasOwnProperty('set'),false);" = true := by kernel_rfl
example : accepts "var ctx=this;var d=Object.getOwnPropertyDescriptor(ctx,'JSON');assert.sameValue(d.value,globalThis.JSON);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Array.prototype,'constructor');assert.sameValue(d.writable,true);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicode');assert.sameValue(typeof d.get,'function');assert.sameValue(d.set,undefined);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(RegExp.prototype,'source');assert.sameValue(d.hasOwnProperty('writable'),false);assert.sameValue(d.hasOwnProperty('set'),true);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Function,'length');assert.sameValue(d.configurable,true);assert.sameValue(d.writable,false);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Number,'MIN_VALUE');assert.sameValue(d.configurable,false);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Object,'getOwnPropertyDescriptor');assert.sameValue(d.value,Object.getOwnPropertyDescriptor);" = true := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'\\u0050I');assert.sameValue(d.value,Math.PI);" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'sin');assert.sameValue(d.value,Math.cos);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(RegExp.prototype,'source');assert.sameValue(d.hasOwnProperty('writable'),true);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags');assert.sameValue(typeof d.get,'string');" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(RegExp.prototype,'source');assert.sameValue(d.set,false);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(this,'decodeURI');assert.sameValue(d.value,globalThis.encodeURI);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(String,'length');assert.sameValue(d.configurable,false);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Object,'hasOwn');assert.sameValue(d.writable,false);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Object.prototype,'constructor');assert.sameValue(d.value,Math.sin);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.enumerable,false);assert.sameValue(d.writable,true);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.writable,false;" = false := by kernel_rfl
example : accepts "var this=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(this.writable,false);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.writable false);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var Object=this;var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.writable,false);" = false := by kernel_rfl
example : accepts "var a=this;var a=Object.getOwnPropertyDescriptor(a,'Infinity');assert.sameValue(a.writable,false);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'caller');assert.sameValue(d,undefined);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.writable,false);x();" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(other.writable,false);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(d.writable,false)" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(RegExp.prototype,'source');assert.sameValue(d.value,RegExp.prototype.source);" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(Iterator.prototype,'constructor');assert.sameValue(typeof d.get,'function');" = false := by kernel_rfl
example : accepts "var d=Object.getOwnPropertyDescriptor(String.prototype,'length');assert.sameValue(d.writable,false);" = false := by kernel_rfl
example : accepts "var h=Object.getOwnPropertyDescriptor(Math,'PI');assert.sameValue(h.writable,false);delete Math.PI;" = false := by kernel_rfl

end Tests
end JsProof.Test262.IntrinsicOwn
