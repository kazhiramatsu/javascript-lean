import Test262RegExpBorrow
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBorrow.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_receiver : accepted "var a=new Object;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(b.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_method : accepted "var a=new Object;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(a.test('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_throw_newline : accepted "var c=false;Object.prototype.exec=RegExp.prototype.exec;try{throw\nnew Test262Error('call '+(c.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_catch_shadow : accepted "var a=new Object;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(a.exec('ok')));}catch(TypeError){assert.sameValue(TypeError instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_extra : accepted "var a=new Object;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(a.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}a.exec('ok');" = false := by kernel_rfl

theorem excluded_primitive_own : accepted "var c=false;c.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(c.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_hoist : accepted "f.test=RegExp.prototype.test;try{f.test('ok');throw new Test262Error('missing');}catch(x){assert.sameValue(x instanceof TypeError,true);}function g(){};" = false := by kernel_rfl

theorem excluded_ctor : accepted "var a=new RegExp;a.exec=RegExp.prototype.exec;try{throw new Test262Error('call '+(a.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_release : accepted "var test=RegExp.prototype.test;try{throw new Test262Error('call '+(test.call(null,'ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_copy : accepted "var a=new Object;a.exec=RegExp.prototype.test;try{throw new Test262Error('call '+(a.exec('ok')));}catch(e){assert.sameValue(e instanceof TypeError,true);}" = false := by kernel_rfl

theorem excluded_indexed : accepted r#"var holder=new Number(2.0);holder.exec=RegExp.prototype.exec;try{throw new Test262Error("result "+(holder["test"]("x")));}catch(e){assert.sameValue(e instanceof TypeError,true);}"# = false := by kernel_rfl

end JsProof.Test262.RegExpBorrow.Boundary

#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_indexed

#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_throw_newline
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_catch_shadow
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_primitive_own
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_hoist
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_ctor
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_release
#print axioms JsProof.Test262.RegExpBorrow.Boundary.excluded_copy
