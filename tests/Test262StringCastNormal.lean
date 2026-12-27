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

theorem normal_primitive : checked r#"var v;var n;var out;n=0;v={[Symbol.toPrimitive](){n+=1;return 'qq';},toString(){throw 'unexpected';},valueOf(){throw 'unexpected';}};out=''.replaceAll.call(v,'q','x');assert.sameValue(out,'xx');assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem normal_fallback : checked r#"var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){n++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem normal_unchanged : checked r#"var n=0;var v={toString(){n++;return '*';}};var out='xy'.replaceAll('z',v);assert.sameValue(out,'xy');assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem normal_skipped : checked r#"var n=0;var v={toString(){n++;return '*';}};var out='xy'.replaceAll('z',v);assert.sameValue(out,'xy');assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem normal_reset : checked r#"var v;var n;var out;n=0;v={[Symbol.toPrimitive](){n+=1;return 'qq';},toString(){throw 'unexpected';},valueOf(){throw 'unexpected';}};out=''.replaceAll.call(v,'q','x');assert.sameValue(out,'xx');assert.sameValue(n,1);n=0;v=1234;out=''.replaceAll.call(v,'2','~');assert.sameValue(out,'1~34');assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem normal_once : checked r#"var n=0;var x={[Symbol.toPrimitive]:undefined,toString:undefined,valueOf(){n++;return 'A';}};var text='yy'.replaceAll('y',x);assert.sameValue(text,'AA');assert.sameValue(n,2);"# = some false := by kernel_rfl

theorem normal_null : checked r#"var x=null;var s='aa'.replaceAll('a',x);assert.sameValue(s,'nullnull');"# = some true := by kernel_rfl

theorem normal_no_match_conversion : checked r#"var total=0;var obj={toString:function(){total+=1;return 'Q';}};var used='p'.replace('x',obj);assert.sameValue(used,'p');assert.sameValue(total,1);"# = some true := by kernel_rfl

end JsProof.Test262.StringCast.Controls

#print axioms JsProof.Test262.StringCast.Controls.normal_primitive
#print axioms JsProof.Test262.StringCast.Controls.normal_fallback
#print axioms JsProof.Test262.StringCast.Controls.normal_unchanged
#print axioms JsProof.Test262.StringCast.Controls.normal_skipped
#print axioms JsProof.Test262.StringCast.Controls.normal_reset
#print axioms JsProof.Test262.StringCast.Controls.normal_once
#print axioms JsProof.Test262.StringCast.Controls.normal_null
#print axioms JsProof.Test262.StringCast.Controls.normal_no_match_conversion
