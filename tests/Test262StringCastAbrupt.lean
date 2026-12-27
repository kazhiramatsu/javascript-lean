import Test262StringCast
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCast.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem abrupt_method : checked r#"var n=0;var v={toString(){n++;throw new Test262Error();}};assert.throws(Test262Error,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem abrupt_symbol : checked r#"var n=0;var v={toString(){n++;throw new Test262Error();}};assert.throws(Test262Error,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);n=0;v={toString(){n++;return Symbol();}};assert.throws(TypeError,function(){'a'.replaceAll('a',v);});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem abrupt_order : checked r#"var k=0;var u={toString(){k+=1;return 'abc';}};var n=0;var v={toString(){n++;throw new Test262Error();}};var stop={toString(){throw 'early';}};assert.throws(Test262Error,function(){''.replaceAll.call(u,v,stop);});assert.sameValue(n,1);assert.sameValue(k,1);"# = some true := by kernel_rfl

theorem abrupt_preserved : checked r#"var k=0;var u={toString(){k+=1;return 'abc';}};var n=0;var v={toString(){n++;throw new Test262Error();}};var stop={toString(){throw 'early';}};assert.throws(Test262Error,function(){''.replaceAll.call(u,v,stop);});assert.sameValue(n,1);assert.sameValue(k,0);"# = some false := by kernel_rfl

theorem abrupt_asi : checked r#"var k=0;var u={toString(){k+=1;return 'abc';}};var n=0;var v={toString(){n++;throw new Test262Error();}}
var stop={toString(){throw 'early';}};assert.throws(Test262Error,function(){''.replaceAll.call(u,v,stop);});assert.sameValue(n,1);assert.sameValue(k,1);"# = some true := by kernel_rfl

theorem abrupt_error : checked r#"var n=0;var v={toString(){n++;throw new Test262Error();}};assert.throws(TypeError,function(){'p'.replaceAll.call('a',v,'b');});assert.sameValue(n,1);"# = some false := by kernel_rfl

end JsProof.Test262.StringCast.Controls

#print axioms JsProof.Test262.StringCast.Controls.abrupt_method
#print axioms JsProof.Test262.StringCast.Controls.abrupt_symbol
#print axioms JsProof.Test262.StringCast.Controls.abrupt_order
#print axioms JsProof.Test262.StringCast.Controls.abrupt_preserved
#print axioms JsProof.Test262.StringCast.Controls.abrupt_asi
#print axioms JsProof.Test262.StringCast.Controls.abrupt_error
