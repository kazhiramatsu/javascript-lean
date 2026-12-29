import Test262StringCodeHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeHooks.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeHooks.lexAll s | none
  let c ← StringCodeHooks.parse ts
  return StringCodeHooks.check c

theorem wrong_text : checked r#"try { var inputBox = {valueOf:function(){throw "held"}, toString:function(){return 5}}; inputBox >>> 0; throw new Test262Error("done " + (inputBox >>> 0)); } catch (caught) { if (caught !== "ignored") { throw new Test262Error("bad " + (caught)); } }
"# = some false := by kernel_rfl
theorem wrong_brands : checked r#"try { var inputBox = {valueOf:function(){throw 'failure'}, toString:function(){return {}}}; inputBox >>> 0; throw new Test262Error("done " + (inputBox >>> 0)); } catch (caught) { if ((caught instanceof TypeError) !== true) { throw new Test262Error("bad " + (caught)); } }
"# = some false := by kernel_rfl
theorem wrong_result : checked r#"var sourceValue = {valueOf:function(){return {}}, toString:function(){return '77'}}
if (String.fromCharCode(sourceValue).charCodeAt(0) !== 11) {throw new Test262Error("unit " + (String.fromCharCode(sourceValue).charCodeAt(0)));}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeHooks.Wrong.wrong_text
#print axioms JsProof.Test262.StringCodeHooks.Wrong.wrong_brands
#print axioms JsProof.Test262.StringCodeHooks.Wrong.wrong_result

end JsProof.Test262.StringCodeHooks.Wrong
