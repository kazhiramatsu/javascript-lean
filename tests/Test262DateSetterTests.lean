import Test262DateSetter
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateSetter.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem rollForward : checked r#"var date=new Date(Date.UTC(2024,1,29));var returnValue,expected;returnValue=date.setUTCMonth(2,0);expected=Date.UTC(2024,1,29);assert.sameValue(returnValue,expected);assert.sameValue(date.getTime(),expected);returnValue=date.setUTCSeconds(60,1);expected=new Date(2024,1,29,0,1,0,1).getTime();assert.sameValue(returnValue,expected);assert.sameValue(date.getTime(),expected);"# = some true := by kernel_rfl

theorem clockMismatch : checked r#"var date=new Date(Date.UTC(2024,1,29));var returnValue,expected;returnValue=date.setUTCMonth(2,0);expected=Date.UTC(2024,1,29);assert.sameValue(returnValue,expected);assert.sameValue(date.getTime(),expected);returnValue=date.setUTCSeconds(60,1);expected=new Date(2024,1,29,0,1,0,0).getTime();assert.sameValue(returnValue,expected);assert.sameValue(date.getTime(),expected);"# = some false := by kernel_rfl

theorem invalidMonth : checked r#"var date=new Date(NaN);var result;result=date.setMonth(3);assert.sameValue(result,NaN);assert.sameValue(date.getTime(),NaN);"# = some true := by kernel_rfl

theorem recoverYear : checked r#"var date=new Date(NaN);var result;result=date.setFullYear(3);assert.sameValue(result,NaN);assert.sameValue(date.getTime(),NaN);"# = some false := by kernel_rfl

theorem directTime : checked r#"var date=new Date(2023,1);var result;result=date.setTime(-1);assert.sameValue(result,-1);assert.sameValue(date.getTime(),-1);"# = some true := by kernel_rfl

theorem previousSlot : checked r#"var date=new Date(2023,1);var result;result=date.setTime(-1);assert.sameValue(result,-1);assert.sameValue(date.getTime(),0);"# = some false := by kernel_rfl

theorem alteredReturn : checked r#"var date=new Date(2023,1);var result;result=date.setTime(-1);assert.sameValue(result,0);assert.sameValue(date.getTime(),-1);"# = some false := by kernel_rfl

theorem explicitReset : checked r#"var date=new Date(2023,1);var result;result=date.setTime(-1);assert.sameValue(result,-1);assert.sameValue(date.getTime(),-1);date=new Date(NaN);result=date.setMonth(3);assert.sameValue(result,NaN);assert.sameValue(date.getTime(),NaN);"# = some true := by kernel_rfl

theorem extraArguments : checked r#"var date=new Date(0);var result;result=date.setUTCSeconds(2,3,4,5);assert.sameValue(result,2003);assert.sameValue(date.getTime(),2003);"# = some true := by kernel_rfl

theorem fourthIgnored : checked r#"var date=new Date(0);var result;result=date.setUTCSeconds(2,3,4,5);assert.sameValue(result,2005);assert.sameValue(date.getTime(),2005);"# = some false := by kernel_rfl

theorem unbound : checked r#"var date=new Date(2023,1);result=date.setTime(-1);assert.sameValue(result,-1);assert.sameValue(date.getTime(),-1);"# = none := by kernel_rfl

theorem differentTarget : checked r#"var date=new Date(2023,1);var result;result=x.setTime(-1);assert.sameValue(result,-1);assert.sameValue(date.getTime(),-1);"# = none := by kernel_rfl

theorem methodMissing : checked r#"var date=new Date(2023,1);var result;result=date.setDay(-1);assert.sameValue(result,-1);assert.sameValue(date.getTime(),-1);"# = none := by kernel_rfl

end JsProof.Test262.DateSetter.Controls

#print axioms JsProof.Test262.DateSetter.pass
#print axioms JsProof.Test262.DateSetter.Controls.extraArguments
#print axioms JsProof.Test262.DateSetter.Controls.fourthIgnored
#print axioms JsProof.Test262.DateSetter.allArguments
#print axioms JsProof.Test262.DateSetter.verified
#print axioms JsProof.Test262.DateSetter.realized
#print axioms JsProof.Test262.DateSetter.action
#print axioms JsProof.Test262.DateSetter.Controls.rollForward
#print axioms JsProof.Test262.DateSetter.Controls.clockMismatch
#print axioms JsProof.Test262.DateSetter.Controls.invalidMonth
#print axioms JsProof.Test262.DateSetter.Controls.recoverYear
#print axioms JsProof.Test262.DateSetter.Controls.directTime
#print axioms JsProof.Test262.DateSetter.Controls.previousSlot
#print axioms JsProof.Test262.DateSetter.Controls.alteredReturn
#print axioms JsProof.Test262.DateSetter.Controls.explicitReset
#print axioms JsProof.Test262.DateSetter.Controls.unbound
#print axioms JsProof.Test262.DateSetter.Controls.differentTarget
#print axioms JsProof.Test262.DateSetter.Controls.methodMissing
