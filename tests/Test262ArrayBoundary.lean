import Test262Array
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_shadow : accepted r#"var Array=[];"# = false := by kernel_rfl

theorem no_assert_shadow : accepted r#"var assert=[];"# = false := by kernel_rfl

theorem cross_realm : accepted r#"var x=new other.Array(3);"# = false := by kernel_rfl

theorem large_integer : accepted r#"var x=Array(9007199254740993);"# = false := by kernel_rfl

theorem fraction_gap : accepted r#"var x=Array(1 .5);"# = false := by kernel_rfl

theorem fraction_comment : accepted r#"var x=Array(1./* gap */5);"# = false := by kernel_rfl

theorem fraction_tail : accepted r#"var x=Array(1.55);"# = false := by kernel_rfl

theorem bad_arity : accepted r#"var x=Array(,1);"# = false := by kernel_rfl

theorem invalid_wrapper : accepted r#"var x=Array(new String(2));"# = false := by kernel_rfl

theorem no_assignment_effects : accepted r#"var x=[]; x.length={valueOf:function(){return 1;}};"# = false := by kernel_rfl

theorem no_handler_return : accepted r#"try{new Array(-1);throw new Test262Error("failed"+(x));}catch(e){}"# = false := by kernel_rfl

theorem wrong_catch_operand : accepted r#"try{new Array(-1);throw new Test262Error("failed"+(x));}catch(e){assert.sameValue(x instanceof RangeError,true);}"# = false := by kernel_rfl

theorem wrong_throws : accepted r#"assert.throws(TypeError,function(){new Array(-1);});"# = false := by kernel_rfl

theorem trailing : accepted r#"var x=[];assert.sameValue(x.length,0);x.push(2);"# = false := by kernel_rfl

theorem compound_guard : accepted r#"var x=[];if(x[0] ! == undefined){throw new Test262Error("error"+(x[0]));}"# = false := by kernel_rfl

theorem new_line_throw : accepted r#"try{new Array(-1);throw
new Test262Error("failed"+(x));}catch(e){assert.sameValue(e instanceof RangeError,true);}"# = false := by kernel_rfl

theorem missing_semicolon : accepted r#"var x=[];assert.sameValue(x.length,0) assert.sameValue(x.length,0);"# = false := by kernel_rfl

end JsProof.Test262.ArrayScripts.Boundary

#print axioms JsProof.Test262.ArrayScripts.Boundary.no_shadow
#print axioms JsProof.Test262.ArrayScripts.Boundary.no_assert_shadow
#print axioms JsProof.Test262.ArrayScripts.Boundary.cross_realm
#print axioms JsProof.Test262.ArrayScripts.Boundary.large_integer
#print axioms JsProof.Test262.ArrayScripts.Boundary.fraction_gap
#print axioms JsProof.Test262.ArrayScripts.Boundary.fraction_comment
#print axioms JsProof.Test262.ArrayScripts.Boundary.fraction_tail
#print axioms JsProof.Test262.ArrayScripts.Boundary.bad_arity
#print axioms JsProof.Test262.ArrayScripts.Boundary.invalid_wrapper
#print axioms JsProof.Test262.ArrayScripts.Boundary.no_assignment_effects
#print axioms JsProof.Test262.ArrayScripts.Boundary.no_handler_return
#print axioms JsProof.Test262.ArrayScripts.Boundary.wrong_catch_operand
#print axioms JsProof.Test262.ArrayScripts.Boundary.wrong_throws
#print axioms JsProof.Test262.ArrayScripts.Boundary.trailing
#print axioms JsProof.Test262.ArrayScripts.Boundary.compound_guard
#print axioms JsProof.Test262.ArrayScripts.Boundary.new_line_throw
#print axioms JsProof.Test262.ArrayScripts.Boundary.missing_semicolon
