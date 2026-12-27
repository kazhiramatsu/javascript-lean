import Test262StringExotic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

namespace JsProof.Test262.StringExotic.Controls

private def checked (s : String) : Option Bool := do
  let .ok ts := lexAll s | none
  return check false (← parse ts)

theorem boxed_index : checked r#"var q=new String('abc');assert.sameValue(q[1],'b');"# = some true := by kernel_rfl

theorem primitive_zero : checked r#"var unit=String('xy');assert.sameValue(unit[-0],'x');assert.sameValue(unit['-0'],undefined);"# = some true := by kernel_rfl

theorem noncanonical : checked r#"var box=new String('xy');assert.sameValue(box['01'],undefined);assert.sameValue(box['1.0'],undefined);"# = some true := by kernel_rfl

theorem nonfinite : checked r#"var val=String('xy');assert.sameValue(val[NaN],undefined);assert.sameValue(val[-Infinity],undefined);"# = some true := by kernel_rfl

theorem field : checked r#"var foo=new String('m');foo.bar=false;assert.sameValue(foo['bar'],false);assert.sameValue(foo[0],'m');"# = some true := by kernel_rfl

theorem out_of_range : checked r#"var text=new String('zz');assert.sameValue(text['4294967295'],undefined);"# = some true := by kernel_rfl

theorem unit_pair : checked r#"var s=String('\uD83E\uDD81');assert.sameValue(s[0],'\uD83E');assert.sameValue(s[1],'\uDD81');assert.sameValue(s.length,2);"# = some true := by kernel_rfl

theorem power_index : checked r#"var word=String('abcde');assert.sameValue(word[Math.pow(2,2)-1],'d');"# = some true := by kernel_rfl

theorem wrong_type : checked r#"var input=String('7');assert.sameValue(input[0],7);"# = some false := by kernel_rfl

theorem index_negative : checked r#"var x=new String('a');assert.sameValue(x[-1],'a');"# = some false := by kernel_rfl

theorem false_miss : checked r#"var y=new String('a');assert.sameValue(y['0'],undefined);"# = some false := by kernel_rfl

theorem false_hit : checked r#"var z=String('a');assert.sameValue(z['00'],'a');"# = some false := by kernel_rfl

theorem wrong_length : checked r#"var phrase=String('hello');assert.sameValue(phrase.length,4);"# = some false := by kernel_rfl

end JsProof.Test262.StringExotic.Controls

#print axioms JsProof.Test262.StringExotic.Controls.boxed_index
#print axioms JsProof.Test262.StringExotic.Controls.primitive_zero
#print axioms JsProof.Test262.StringExotic.Controls.noncanonical
#print axioms JsProof.Test262.StringExotic.Controls.nonfinite
#print axioms JsProof.Test262.StringExotic.Controls.field
#print axioms JsProof.Test262.StringExotic.Controls.out_of_range
#print axioms JsProof.Test262.StringExotic.Controls.unit_pair
#print axioms JsProof.Test262.StringExotic.Controls.power_index
#print axioms JsProof.Test262.StringExotic.Controls.wrong_type
#print axioms JsProof.Test262.StringExotic.Controls.index_negative
#print axioms JsProof.Test262.StringExotic.Controls.false_miss
#print axioms JsProof.Test262.StringExotic.Controls.false_hit
#print axioms JsProof.Test262.StringExotic.Controls.wrong_length
