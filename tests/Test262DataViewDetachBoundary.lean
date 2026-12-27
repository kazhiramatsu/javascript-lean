import Test262DataViewDetach
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewDetach.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem direct : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$262.detachArrayBuffer(b);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem shadow : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);var $DETACHBUFFER=b;assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem shadow_host : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);var $262=b;assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem bad_case : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$detachbuffer(b);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem alias_helper : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);var helper=$DETACHBUFFER;assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem return_alias : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);var c=$DETACHBUFFER(b);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem empty : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER();assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem extra : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b,undefined);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem nested : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(d.buffer.buffer);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem wrong : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(d.byteLength);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem split : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACH BUFFER(b);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem method : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);b.transfer(0);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem second_call : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b)();assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem unclosed : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b;assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem no_semi : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b)assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem expr : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b||d);assert.throws(TypeError,function(){d.getUint8(0);});" = false := by kernel_rfl

theorem no_observation : accepted "var b=new ArrayBuffer(16);var d=new DataView(b,4,8);$DETACHBUFFER(b);" = false := by kernel_rfl

end JsProof.Test262.DataViewDetach.Boundary

#print axioms JsProof.Test262.DataViewDetach.Boundary.direct
#print axioms JsProof.Test262.DataViewDetach.Boundary.shadow
#print axioms JsProof.Test262.DataViewDetach.Boundary.shadow_host
#print axioms JsProof.Test262.DataViewDetach.Boundary.bad_case
#print axioms JsProof.Test262.DataViewDetach.Boundary.alias_helper
#print axioms JsProof.Test262.DataViewDetach.Boundary.return_alias
#print axioms JsProof.Test262.DataViewDetach.Boundary.empty
#print axioms JsProof.Test262.DataViewDetach.Boundary.extra
#print axioms JsProof.Test262.DataViewDetach.Boundary.nested
#print axioms JsProof.Test262.DataViewDetach.Boundary.wrong
#print axioms JsProof.Test262.DataViewDetach.Boundary.split
#print axioms JsProof.Test262.DataViewDetach.Boundary.method
#print axioms JsProof.Test262.DataViewDetach.Boundary.second_call
#print axioms JsProof.Test262.DataViewDetach.Boundary.unclosed
#print axioms JsProof.Test262.DataViewDetach.Boundary.no_semi
#print axioms JsProof.Test262.DataViewDetach.Boundary.expr
#print axioms JsProof.Test262.DataViewDetach.Boundary.no_observation
