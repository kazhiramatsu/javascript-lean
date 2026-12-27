import Test262MethodTraits
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MethodTraits.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_alias : checked r#"var f=String.prototype.repeat; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(e){if ((e instanceof TypeError)!==true) { throw new Test262Error('unexpected' + (e)); }};"# = some true := by kernel_rfl

theorem errors_wrong : checked r#"var f=String.prototype.at; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(e){if ((e instanceof TypeError)!==false) { throw new Test262Error('unexpected' + (e)); }};"# = some false := by kernel_rfl

theorem errors_native : checked r#"var f=RegExp.prototype.exec; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(e){assert.sameValue(e instanceof TypeError,true,'required');};"# = some true := by kernel_rfl

theorem errors_fallback : checked r#"var f=String.prototype.localeCompare; try {var x=new f; throw new Test262Error('unexpected '+(x));} catch(e){if(e instanceof Test262Error)throw e;};"# = some true := by kernel_rfl

theorem thrower_braced : checked r#"var build=String.prototype.split; try {var x=new build; Test262Error.thrower('bad');} catch(e){if(e instanceof Test262Error){throw e;}}"# = some true := by kernel_rfl

theorem thrower_wrong_binding : checked r#"var build=String.prototype.split; try {var x=new build; Test262Error.thrower('bad');} catch(e){if(e instanceof Test262Error){throw x;}}"# = none := by kernel_rfl

theorem thrower_extra : checked r#"var build=String.prototype.split; try {var x=new build; Test262Error.thrower('bad');} catch(e){if(e instanceof Test262Error){throw e;} other();}"# = none := by kernel_rfl

theorem errors_assert_alias : checked r#"var BUILD=Math.floor;assert.throws(TypeError,function(){new BUILD;});"# = some true := by kernel_rfl

theorem errors_assert_call : checked r#"var make=RegExp.prototype.exec;assert.throws(TypeError,function(){new make();},'native failure');"# = some true := by kernel_rfl

end JsProof.Test262.MethodTraits.Controls

#print axioms JsProof.Test262.MethodTraits.Controls.thrower_braced
#print axioms JsProof.Test262.MethodTraits.Controls.thrower_wrong_binding
#print axioms JsProof.Test262.MethodTraits.Controls.thrower_extra
#print axioms JsProof.Test262.MethodTraits.Controls.errors_alias
#print axioms JsProof.Test262.MethodTraits.Controls.errors_wrong
#print axioms JsProof.Test262.MethodTraits.Controls.errors_native
#print axioms JsProof.Test262.MethodTraits.Controls.errors_fallback
#print axioms JsProof.Test262.MethodTraits.Controls.errors_assert_alias
#print axioms JsProof.Test262.MethodTraits.Controls.errors_assert_call
