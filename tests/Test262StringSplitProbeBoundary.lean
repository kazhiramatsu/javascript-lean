import Test262StringSplitProbe
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitProbe.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_intrinsic : accepted "var Array=function(){return \"idnull20\";}().split(null); assert.sameValue(Array.constructor,Array); assert.sameValue(Array.length,2); assert.sameValue(y[0],\"id\"); assert.sameValue(y[1],\"20\");" = false := by kernel_rfl

theorem return_break : accepted "var y=function(){return\n\"idnull20\";}().split(null); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"id\"); assert.sameValue(y[1],\"20\");" = false := by kernel_rfl

theorem free_value : accepted "var y=function(){return unbound;}().split(null); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,2); assert.sameValue(y[0],\"id\"); assert.sameValue(y[1],\"20\");" = false := by kernel_rfl

theorem effect_tail : accepted "var x=new Boolean; x.split=String.prototype.split; var y=x.split(\"c\"!==\"\\u0063\",function(){return 1;}(),err()); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],\"\");" = false := by kernel_rfl

theorem alias_mismatch : accepted "var src={toString:function(){}};var y=String(other).split(void 0); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,1); assert.sameValue(y[0],\"undefined\");" = false := by kernel_rfl

theorem captured_length : accepted "var src={toString:function(){return \"ok\";}};var y=String(src).split(\"\"); assert.sameValue(y.constructor,Array); assert.sameValue(y.length,src.length); for(var i=0; i<src.length; i++){ assert.sameValue(src.charAt(i), y[i]); }" = false := by kernel_rfl

theorem index_range : accepted "var base=new String(\"test\");var z=base.split(\"\");assert.sameValue(z.constructor,Array);assert.sameValue(z.length,base.length);assert.sameValue(z[1],\"e\");assert.sameValue(z[4294967295],undefined);" = false := by kernel_rfl

theorem other_number : accepted "var k=new Number(-2e21); k.split=String.prototype.split;var z=k.split();assert.sameValue(z.constructor,Array);assert.sameValue(z.length,1);assert.sameValue(z[0],z.toString());" = false := by kernel_rfl

theorem other_reference : accepted "var obj=\"one\"; var values=[a];var a=obj.split(void 0);assert.sameValue(a.constructor,Array);assert.sameValue(a.length,values.length);for(var j=0;j<values.length;j++){assert.sameValue(values[j],a[j]);}" = false := by kernel_rfl

theorem wrong_array : accepted "var base=\"entry\";var out=base.split();assert.sameValue(Array.isArray(base),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);out=base.split(undefined);assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);" = false := by kernel_rfl

theorem wrong_target : accepted "var base=\"entry\";var out=base.split();assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);next=base.split(undefined);assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);" = false := by kernel_rfl

theorem wrong_subject : accepted "var base=\"entry\";var out=base.split();assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);out=out.split(undefined);assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);" = false := by kernel_rfl

theorem leftover : accepted "var base=\"entry\";var out=base.split();assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);out=base.split(undefined);assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);fail();" = false := by kernel_rfl

end JsProof.Test262.StringSplitProbe.Boundary

#print axioms JsProof.Test262.StringSplitProbe.Boundary.shadow_intrinsic
#print axioms JsProof.Test262.StringSplitProbe.Boundary.return_break
#print axioms JsProof.Test262.StringSplitProbe.Boundary.free_value
#print axioms JsProof.Test262.StringSplitProbe.Boundary.effect_tail
#print axioms JsProof.Test262.StringSplitProbe.Boundary.alias_mismatch
#print axioms JsProof.Test262.StringSplitProbe.Boundary.captured_length
#print axioms JsProof.Test262.StringSplitProbe.Boundary.index_range
#print axioms JsProof.Test262.StringSplitProbe.Boundary.other_number
#print axioms JsProof.Test262.StringSplitProbe.Boundary.other_reference
#print axioms JsProof.Test262.StringSplitProbe.Boundary.wrong_array
#print axioms JsProof.Test262.StringSplitProbe.Boundary.wrong_target
#print axioms JsProof.Test262.StringSplitProbe.Boundary.wrong_subject
#print axioms JsProof.Test262.StringSplitProbe.Boundary.leftover
