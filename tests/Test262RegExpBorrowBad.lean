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

theorem bad_own : checked r#"var a=new Object;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(a.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,false);}"# = some false := by kernel_rfl

theorem bad_bare : checked r#"var test=RegExp.prototype.test;try{throw new Test262Error('call '+(test('ok')));}catch(e){assert.sameValue(e instanceof TypeError,false);}"# = some false := by kernel_rfl

theorem bad_function : checked r#"f.test=RegExp.prototype.test;try{f.test('ok');throw new Test262Error('missing');}catch(x){assert.sameValue(x instanceof TypeError,false);}function f(){};"# = some false := by kernel_rfl

theorem bad_prototype : checked r#"var c=false;Object.prototype.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(c.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,false);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpBorrow.Controls

#print axioms JsProof.Test262.RegExpBorrow.Controls.bad_own
#print axioms JsProof.Test262.RegExpBorrow.Controls.bad_bare
#print axioms JsProof.Test262.RegExpBorrow.Controls.bad_function
#print axioms JsProof.Test262.RegExpBorrow.Controls.bad_prototype
