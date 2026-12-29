import Test262DatePoison
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePoison.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DatePoison.lexAll s | return false
  return (DatePoison.parse ts).isSome

theorem excluded_restricted_throw : admitted r#"function Bad(n){this.value=n; this.valueOf=function(){ throw
new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(new Bad(3)); });
"# = false := by kernel_rfl
theorem excluded_line_arrow : admitted r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, ()
=> { new Date(new Bad(3)); });
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function Bad(Test262Error){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(new Bad(3)); });
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(new Bad(9),new Bad(8),new Bad(7),new Bad(6),new Bad(5),new Bad(4),new Bad(3),new Bad(2)); });
"# = false := by kernel_rfl
theorem excluded_no_throw : admitted r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(1,3); });
"# = false := by kernel_rfl
theorem excluded_wrong_order : admitted r#"function Bad(n){this.value=n; this.elsewhere=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(new Bad(3)); });
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DatePoison.Boundary.excluded_restricted_throw
#print axioms JsProof.Test262.DatePoison.Boundary.excluded_line_arrow
#print axioms JsProof.Test262.DatePoison.Boundary.excluded_shadow
#print axioms JsProof.Test262.DatePoison.Boundary.excluded_extra
#print axioms JsProof.Test262.DatePoison.Boundary.excluded_no_throw
#print axioms JsProof.Test262.DatePoison.Boundary.excluded_wrong_order

end JsProof.Test262.DatePoison.Boundary
