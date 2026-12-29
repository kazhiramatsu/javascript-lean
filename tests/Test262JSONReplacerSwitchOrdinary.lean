import Test262JSONReplacerSwitch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerSwitch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONReplacerSwitch.lexAll s | none
  let c ← JSONReplacerSwitch.parse ts
  return JSONReplacerSwitch.check c

theorem nested : checked r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return 3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = some true := by kernel_rfl
theorem first : checked r#"var seed=4;var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return 4;case '':return 5;}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = some true := by kernel_rfl
theorem primitive : checked r#"var seed=true;var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return true;}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerSwitch.Ordinary.nested
#print axioms JsProof.Test262.JSONReplacerSwitch.Ordinary.first
#print axioms JsProof.Test262.JSONReplacerSwitch.Ordinary.primitive

end JsProof.Test262.JSONReplacerSwitch.Ordinary
