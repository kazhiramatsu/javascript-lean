import Test262DateBoolean
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateBoolean.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateBoolean.lexAll s | return false
  return (DateBoolean.parse ts).isSome

theorem excluded_strict_equal : admitted r#"Date.prototype.toString=function(){return -0;};
Date.prototype.valueOf=function(){return 1;};
assert.sameValue(new Date === false,true);
assert.sameValue(true == new Date,false);
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"Date.prototype.toString=function(){return
-0;};
Date.prototype.valueOf=function(){return 1;};
assert.sameValue(new Date == false,true);
assert.sameValue(true == new Date,false);
"# = false := by kernel_rfl
theorem excluded_post_comment : admitted r#"Date.prototype.toString=function(){return /*
*/1;};
Date.prototype.valueOf=function(){return 9;};
assert.sameValue(false == new Date,false);
assert.sameValue(new Date == true,true);
"# = false := by kernel_rfl
theorem excluded_not_constructed : admitted r#"Date.prototype.toString=function(){return -0;};
Date.prototype.valueOf=function(){return 1;};
assert.sameValue(Date() == false,true);
assert.sameValue(true == new Date,false);
"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"Date.prototype.valueOf=function(){return -0;};
Date.prototype.valueOf=function(){return 1;};
assert.sameValue(new Date == false,true);
assert.sameValue(true == new Date,false);
"# = false := by kernel_rfl
theorem excluded_modified_receiver : admitted r#"Date.prototype.toString=function(){return 1;};
Date.prototype.valueOf=function(){return 9;};
assert.sameValue(false == other,false);
assert.sameValue(new Date == true,true);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateBoolean.Boundary.excluded_strict_equal
#print axioms JsProof.Test262.DateBoolean.Boundary.excluded_line
#print axioms JsProof.Test262.DateBoolean.Boundary.excluded_post_comment
#print axioms JsProof.Test262.DateBoolean.Boundary.excluded_not_constructed
#print axioms JsProof.Test262.DateBoolean.Boundary.excluded_hook
#print axioms JsProof.Test262.DateBoolean.Boundary.excluded_modified_receiver

end JsProof.Test262.DateBoolean.Boundary
