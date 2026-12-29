import Test262DatePoison
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePoison.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DatePoison.lexAll s | none
  let c ← DatePoison.parse ts
  return DatePoison.check c

theorem wrong_exception : checked r#"function Bad(n){this.value=n; this.valueOf=function(){ throw new Test262Error(); }; this.toString=function(){};}
assert.throws(TypeError, () => { new Date(new Bad(3)); });
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DatePoison.Wrong.wrong_exception

end JsProof.Test262.DatePoison.Wrong
