import Test262StringCalls
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCalls.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem borrowed_number : checked r#"var y = new Object(51); y.charAt = String.prototype.charAt; if(y.charAt(false)+y.charAt(true)!=="51"){throw new Test262Error("order");}"# = some true := by kernel_rfl

theorem borrowed_bool : checked r#"var b=new Boolean; b.charAt=String.prototype.charAt; if(b.charAt(true+1)!=="l"){throw new Test262Error("boolean");}"# = some true := by kernel_rfl

theorem borrowed_bad : checked r#"var b=new Boolean(); b.substring=String.prototype.substring; if(b.substring(1,2)!=="b"){throw new Test262Error("substring");}"# = some false := by kernel_rfl

theorem borrowed_array : checked r#"var a=new Array(6,7,8); a.substring=String.prototype.substring; if(a.substring(0,4)!=="6,7,"){throw new Test262Error("array");}"# = some true := by kernel_rfl

theorem borrowed_array_order : checked r#"var a=new Array(6,7,8); a.substring=String.prototype.substring; if(a.substring(0,4)!=="8,7,"){throw new Test262Error("order");}"# = some false := by kernel_rfl

theorem borrowed_custom : checked r#"var obj={toString:function(){return "camera";}}; obj.slice=String.prototype.slice; if(obj.slice(1,4)!=="ame"){throw new Test262Error("custom");}"# = some true := by kernel_rfl

theorem borrowed_empty : checked r#"var z={valueOf:function(){},toString:void 0}; if(new String(z).substring(0,3)!=="und"){throw new Test262Error("empty");}"# = some true := by kernel_rfl

theorem borrowed_primitive : checked r#"Number.prototype.slice=String.prototype.slice; var n=73; if(n.slice(1)!=="3"){throw new Test262Error("base");}"# = some true := by kernel_rfl

theorem borrowed_prototype : checked r#"var o=new Object();o.slice=String.prototype.slice; if(o.slice(8,o.toString().length)!=="Object]"){throw new Test262Error("length");}"# = some true := by kernel_rfl

theorem borrowed_last : checked r#"var q={toString:function(){return "ba";}}
var p={valueOf:function(){return NaN;}}
var s="bababa"; if(s.lastIndexOf(q,p)!==4){throw new Test262Error("last");}"# = some true := by kernel_rfl

theorem borrowed_effect : checked r#"var b=new Boolean; b.lastIndexOf=String.prototype.lastIndexOf; if(b.lastIndexOf("x" !== "x",function(){return 0;}(),null)!==0){throw new Test262Error("args");}"# = some true := by kernel_rfl

end JsProof.Test262.StringCalls.Controls

#print axioms JsProof.Test262.StringCalls.Controls.borrowed_number
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_bool
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_bad
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_array
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_array_order
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_custom
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_empty
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_primitive
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_prototype
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_last
#print axioms JsProof.Test262.StringCalls.Controls.borrowed_effect
