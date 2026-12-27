import Test262DataViewPrimitive
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewPrimitive.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_receiver : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(buf.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem shadow_global : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function Object(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem shadow_view : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function view(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem wrong_custom : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw new Foreign(); }}); }); assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem same_error : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function poison(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw new BadIndex(); }}); }); assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem accessor : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({get valueOf(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem effect : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ view.setInt8(1,2); return 1; }}), 258n);" = false := by kernel_rfl

theorem unknown_key : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({value:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem duplicate : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:null,valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem separator : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({toString:null valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem not_big : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getUint32({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem malformed_literal : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258 n);" = false := by kernel_rfl

theorem return_asi : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return\n1; }}), 258n);" = false := by kernel_rfl

theorem throw_asi : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toPrimitive]:function(){ throw\r\nnew BadIndex(); }}); }); assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem wrong_symbol : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.throws(BadIndex, function(){ view.getBigUint64({[Symbol.toStringTag]:function(){ throw new BadIndex(); }}); }); assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n);" = false := by kernel_rfl

theorem argument : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(x){ return 1; }}), 258n);" = false := by kernel_rfl

theorem suffix : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} assert.sameValue(view.getBigUint64({valueOf:function(){ return 1; }}), 258n); throw 1;" = false := by kernel_rfl

theorem empty : accepted "var buf=new ArrayBuffer(10); var view=new DataView(buf); view.setUint8(7,1); view.setUint8(8,2); function poison(){ throw new Test262Error(); } function BadIndex(){} " = false := by kernel_rfl

end JsProof.Test262.DataViewPrimitive.Boundary

#print axioms JsProof.Test262.DataViewPrimitive.Boundary.wrong_receiver
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.shadow_global
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.shadow_view
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.wrong_custom
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.same_error
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.accessor
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.effect
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.unknown_key
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.duplicate
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.separator
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.not_big
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.malformed_literal
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.return_asi
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.throw_asi
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.wrong_symbol
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.argument
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.suffix
#print axioms JsProof.Test262.DataViewPrimitive.Boundary.empty
