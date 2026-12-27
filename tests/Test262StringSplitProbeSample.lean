import Test262StringSplitProbe
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringSplitProbe.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem sample_indices : checked r#"var base=new String("test");var z=base.split("");assert.sameValue(z.constructor,Array);assert.sameValue(z.length,base.length);assert.sameValue(z[1],"e");assert.sameValue(z[4],undefined);"# = some true := by kernel_rfl

theorem sample_number : checked r#"var k=new Number(-2e21); k.split=String.prototype.split;var z=k.split();assert.sameValue(z.constructor,Array);assert.sameValue(z.length,1);assert.sameValue(z[0],k.toString());"# = some true := by kernel_rfl

theorem sample_alias : checked r#"var obj="one"; var values=[obj];var a=obj.split(void 0);assert.sameValue(a.constructor,Array);assert.sameValue(a.length,values.length);for(var j=0;j<values.length;j++){assert.sameValue(values[j],a[j]);}"# = some true := by kernel_rfl

theorem sample_empty : checked r#"var item=new String();var r=item.split("");assert.sameValue(r.constructor,Array);assert.sameValue(r.length,0);assert.sameValue(r[0],undefined);"# = some true := by kernel_rfl

theorem sample_repeated : checked r#"var base="entry";var out=base.split();assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);out=base.split(undefined);assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);"# = some true := by kernel_rfl

theorem sample_second : checked r#"var base="entry";var out=base.split();assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);out=base.split("n");assert.sameValue(Array.isArray(out),true);assert.sameValue(out.length,1);assert.sameValue(out[0],base);"# = some false := by kernel_rfl

theorem sample_length : checked r#"var base=new String("test");var z=base.split("");assert.sameValue(z.constructor,Array);assert.sameValue(z.length,3);assert.sameValue(z[1],"e");assert.sameValue(z[4],undefined);"# = some false := by kernel_rfl

theorem sample_missing : checked r#"var base=new String("test");var z=base.split("");assert.sameValue(z.constructor,Array);assert.sameValue(z.length,base.length);assert.sameValue(z[1],"e");assert.sameValue(z[3],undefined);"# = some false := by kernel_rfl

theorem sample_wrong : checked r#"var item=new String();var r=item.split("");assert.sameValue(r.constructor,Array);assert.sameValue(r.length,0);assert.sameValue(r[0],"");"# = some false := by kernel_rfl

end JsProof.Test262.StringSplitProbe.Controls

#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_indices
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_number
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_alias
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_empty
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_repeated
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_second
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_length
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_missing
#print axioms JsProof.Test262.StringSplitProbe.Controls.sample_wrong
