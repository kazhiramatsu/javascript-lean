import Test262RegExpBorrow
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpBorrow.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem method_plain : checked r#"var a=new Object;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(a.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem method_detached : checked r#"var test=RegExp.prototype.test;try{throw new Test262Error('call '+(test('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem method_function : checked r#"f.test=RegExp.prototype.test;try{f.test('ok');throw new Test262Error('missing');}catch(x){assert.sameValue(x instanceof TypeError,true);}function f(){};"# = some true := by kernel_rfl

theorem method_math : checked r#"var x=Math;x.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(x.exec('x')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem method_box : checked r#"var b=new String('abc');b.test=RegExp.prototype.test;try{throw new Test262Error('call '+(b.test('b')));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

theorem method_indexed : checked r#"var holder=new Number(2.0);holder.exec=RegExp.prototype.exec;try{throw new Test262Error("result "+(holder["exec"]("x")));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpBorrow.Controls

#print axioms JsProof.Test262.RegExpBorrow.Controls.method_indexed

#print axioms JsProof.Test262.RegExpBorrow.Controls.method_plain
#print axioms JsProof.Test262.RegExpBorrow.Controls.method_detached
#print axioms JsProof.Test262.RegExpBorrow.Controls.method_function
#print axioms JsProof.Test262.RegExpBorrow.Controls.method_math
#print axioms JsProof.Test262.RegExpBorrow.Controls.method_box
