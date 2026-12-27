import Test262RegexpFlags
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegexpFlags.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_owner : accepted "var get=Object.getOwnPropertyDescriptor(String.prototype,\"flags\").get;var item={};item.unicodeSets=[];assert.sameValue(get.call(item),\"v\");item.unicodeSets=NaN;assert.sameValue(get.call(item),\"\");" = false := by kernel_rfl

theorem wrong_get : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").set;var item={};item.unicodeSets=[];assert.sameValue(get.call(item),\"v\");item.unicodeSets=NaN;assert.sameValue(get.call(item),\"\");" = false := by kernel_rfl

theorem unbound : accepted "var item={};item.unicodeSets=[];assert.sameValue(get.call(item),\"v\");item.unicodeSets=NaN;assert.sameValue(get.call(item),\"\");" = false := by kernel_rfl

theorem setter : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;var item={};item.flags=[];assert.sameValue(get.call(item),\"v\");item.unicodeSets=NaN;assert.sameValue(get.call(item),\"\");" = false := by kernel_rfl

theorem shared : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;var get={};item.unicodeSets=[];assert.sameValue(get.call(item),\"v\");item.unicodeSets=NaN;assert.sameValue(get.call(item),\"\");" = false := by kernel_rfl

theorem double : accepted "assert.sameValue(/b/iygdd.flags,\"dgiy\");" = false := by kernel_rfl

theorem unicode : accepted "assert.sameValue(new RegExp(\"\", \"uv\").flags,\"givy\");" = false := by kernel_rfl

theorem not_empty : accepted "assert.sameValue(new RegExp(\"x\", \"yvig\").flags,\"givy\");" = false := by kernel_rfl

theorem invalid : accepted "assert.sameValue(/+/iydg.flags,\"dgiy\");" = false := by kernel_rfl

theorem call : accepted "var seen=\"\";var receiver={get sticky(){seen+=\"Z\";},get unicodeSets(){seen+=\"V\";},get global(){seen+=\"A\";},};var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;get.apply(receiver);assert.sameValue(seen,\"AVZ\");" = false := by kernel_rfl

theorem free : accepted "var seen=\"\";var receiver={get sticky(){other+=\"Z\";},get unicodeSets(){seen+=\"V\";},get global(){seen+=\"A\";},};var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;get.call(receiver);assert.sameValue(seen,\"AVZ\");" = false := by kernel_rfl

theorem duplicate : accepted "var seen=\"\";var receiver={get global(){seen+=\"Z\";},get unicodeSets(){seen+=\"V\";},get global(){seen+=\"A\";},};var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;get.call(receiver);assert.sameValue(seen,\"AVZ\");" = false := by kernel_rfl

theorem extra : accepted "assert.throws(Test262Error,function(){get.call({get unicodeSets(){throw new Test262Error();},});});outside();" = false := by kernel_rfl

theorem wrong_tag : accepted "var seen=\"\";var receiver={get sticky(){seen+=\"Z\";},get unicodeSets(){seen+=\"V\";},get global(){seen+=\"A\";},};var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;get.call(receiver);assert.sameValue(receiver,\"AVZ\");" = false := by kernel_rfl

theorem mismatch : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;var item={};item.unicodeSets=[];assert.sameValue(get.call(other),\"v\");item.unicodeSets=NaN;assert.sameValue(get.call(item),\"\");" = false := by kernel_rfl

theorem unknown : accepted "var get=Object.getOwnPropertyDescriptor(RegExp.prototype,\"flags\").get;assert.sameValue(get.call({global:true}),\"g\");" = false := by kernel_rfl

end JsProof.Test262.RegexpFlags.Boundary

#print axioms JsProof.Test262.RegexpFlags.Boundary.wrong_owner
#print axioms JsProof.Test262.RegexpFlags.Boundary.wrong_get
#print axioms JsProof.Test262.RegexpFlags.Boundary.unbound
#print axioms JsProof.Test262.RegexpFlags.Boundary.setter
#print axioms JsProof.Test262.RegexpFlags.Boundary.shared
#print axioms JsProof.Test262.RegexpFlags.Boundary.double
#print axioms JsProof.Test262.RegexpFlags.Boundary.unicode
#print axioms JsProof.Test262.RegexpFlags.Boundary.not_empty
#print axioms JsProof.Test262.RegexpFlags.Boundary.invalid
#print axioms JsProof.Test262.RegexpFlags.Boundary.call
#print axioms JsProof.Test262.RegexpFlags.Boundary.free
#print axioms JsProof.Test262.RegexpFlags.Boundary.duplicate
#print axioms JsProof.Test262.RegexpFlags.Boundary.extra
#print axioms JsProof.Test262.RegexpFlags.Boundary.wrong_tag
#print axioms JsProof.Test262.RegexpFlags.Boundary.mismatch
#print axioms JsProof.Test262.RegexpFlags.Boundary.unknown
