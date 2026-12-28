import Test262DescriptorCallbacks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorCallbacks.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorCallbacks.parse ts).isSome

theorem excluded_return_break : admitted r#"var called=false;var o={n:1};var recv=function(p,q){called=true;return
this;};Object.defineProperty(o,"s",{get:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl
theorem excluded_reserved_formal : admitted r#"var called=false;var o={n:1};var recv=function(p,arguments){called=true;return this;};Object.defineProperty(o,"s",{get:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl
theorem excluded_shadowed_script : admitted r#"var called=false;var Object={n:1};var recv=function(p,q){called=true;return this;};Object.defineProperty(o,"s",{get:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl
theorem excluded_dynamic_name : admitted r#"var called=false;var o={n:1};var recv=function(p,q){called=true;return this;};Object.defineProperty(o,called,{get:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl
theorem excluded_changed_kind : admitted r#"var called=false;var o={n:1};var recv=function(p,q){called=true;return this;};Object.defineProperty(o,"s",{value:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl
theorem excluded_extra_attr : admitted r#"var called=false;var o={n:1};var recv=function(p,q){called=true;return this;};Object.defineProperty(o,"s",{get:recv,set:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl
theorem excluded_prototype_field : admitted r#"var called=false;var o={n:1};var recv=function(p,q){called=true;return this;};Object.defineProperty(o,"__proto__",{get:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,o);assert(called);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_return_break
#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_reserved_formal
#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_shadowed_script
#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_dynamic_name
#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_changed_kind
#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_extra_attr
#print axioms JsProof.Test262.DescriptorCallbacks.Boundary.excluded_prototype_field
end JsProof.Test262.DescriptorCallbacks.Boundary
