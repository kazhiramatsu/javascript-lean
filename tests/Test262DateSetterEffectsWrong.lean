import Test262DateSetterEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSetterEffects.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateSetterEffects.lexAll s | none
  let c ← DateSetterEffects.parse ts
  return DateSetterEffects.check c

theorem ignored_argument : checked r#"var global=0;var date;date=new Date(0).setMinutes({valueOf:function(){global=14}},NaN,{valueOf:function(){global=3;}});assert.sameValue(global,14);"# = some false := by kernel_rfl
theorem missing_effect : checked r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){global=8}});assert.sameValue(global,0);"# = some false := by kernel_rfl
theorem wrong_register : checked r#"var global = 0;
var date;
var secondGlobal = 0;
date = new Date(0).setUTCHours(NaN, {valueOf:function(){global=800}}, {valueOf:function(){secondGlobal=101}});
assert.sameValue(global,800);
assert.sameValue(secondGlobal,800);
date = new Date(NaN).setYear({valueOf:function(){global=314}});
assert.sameValue(global,314);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateSetterEffects.Wrong.ignored_argument
#print axioms JsProof.Test262.DateSetterEffects.Wrong.missing_effect
#print axioms JsProof.Test262.DateSetterEffects.Wrong.wrong_register

end JsProof.Test262.DateSetterEffects.Wrong
