import Test262DateSetterEffects
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSetterEffects.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateSetterEffects.lexAll s | none
  let c ← DateSetterEffects.parse ts
  return DateSetterEffects.check c

theorem invalid_date : checked r#"var global=0;var date;date=new Date(NaN).setUTCDate({valueOf:function(){global=8}});assert.sameValue(global,8);"# = some true := by kernel_rfl
theorem later_wins : checked r#"var global=0;var date;date=new Date(0).setMinutes({valueOf:function(){global=14}},NaN,{valueOf:function(){global=3;}});assert.sameValue(global,3);"# = some true := by kernel_rfl
theorem year_legacy : checked r#"var global = 0;
var date;
var secondGlobal = 0;
date = new Date(0).setUTCHours(NaN, {valueOf:function(){global=800}}, {valueOf:function(){secondGlobal=101}});
assert.sameValue(global,800);
assert.sameValue(secondGlobal,101);
date = new Date(NaN).setYear({valueOf:function(){global=314}});
assert.sameValue(global,314);
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateSetterEffects.Ordinary.invalid_date
#print axioms JsProof.Test262.DateSetterEffects.Ordinary.later_wins
#print axioms JsProof.Test262.DateSetterEffects.Ordinary.year_legacy

end JsProof.Test262.DateSetterEffects.Ordinary
