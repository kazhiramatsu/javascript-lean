import Test262JSONReplacerSwitch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONReplacerSwitch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONReplacerSwitch.lexAll s | return false
  return (JSONReplacerSwitch.parse ts).isSome

theorem excluded_dynamic : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return seed;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return x=3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_param : admitted r#"var seed={z:[3,'y']};var f=function(p,p){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return 3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(x){case '':return {z:null};case 'z':return [null,null];case '0':return 3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_test : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(p,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return 3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_fall : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return
3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {__proto__:null};case 'z':return [null,null];case '0':return 3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));"# = false := by kernel_rfl
theorem excluded_last : admitted r#"var seed={z:[3,'y']};var f=function(p,x){assert.sameValue(x,null);switch(p){case '':return {z:null};case 'z':return [null,null];case '0':return 3;case '1':return 'y';}throw new Test262Error('missing');};assert.sameValue(JSON.stringify(null,f),JSON.stringify(seed));more();"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_dynamic
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_mutation
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_param
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_scope
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_test
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_fall
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_newline
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_proto
#print axioms JsProof.Test262.JSONReplacerSwitch.Boundary.excluded_last

end JsProof.Test262.JSONReplacerSwitch.Boundary
