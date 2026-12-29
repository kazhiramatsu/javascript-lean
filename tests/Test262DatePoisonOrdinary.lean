import Test262DatePoison
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePoison.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePoison.lexAll s | none
  let c ← DatePoison.parse ts
  return DatePoison.check c

theorem default_hint : checked r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(new Bad(3)); });
"# = some true := by kernel_rfl
theorem stop_before_suffix : checked r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(1,new Bad(3),new Bad(5)); });
assert.throws(Test262Error, () => { new Date(1,2,new Bad(6)); });
"# = some true := by kernel_rfl
theorem eager_arguments : checked r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(Test262Error, () => { new Date(new Bad(9),new Bad(8),new Bad(7),new Bad(6),new Bad(5),new Bad(4),new Bad(3)); });
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DatePoison.Ordinary.default_hint
#print axioms JsProof.Test262.DatePoison.Ordinary.stop_before_suffix
#print axioms JsProof.Test262.DatePoison.Ordinary.eager_arguments

end JsProof.Test262.DatePoison.Ordinary
