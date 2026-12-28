import Test262DateClip
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateClip.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := DateWhole.lexAll body | none
  return check (← parse ts)

theorem beyond : checked r#"var edge=8.64e15;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = some true := by kernel_rfl

theorem moreThanOnce : checked r#"var edge=864E+13;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);date=new Date(300);returnValue=date.setTime(edge+13);assert.sameValue(returnValue,NaN);"# = some true := by kernel_rfl

theorem lowerLimit : checked r#"var edge=8.64e15;var date=new Date(-8640000000000000);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(-1);assert.sameValue(returnValue,NaN);"# = some true := by kernel_rfl

theorem exactLimit : checked r#"var edge=864E+13;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(0);assert.sameValue(returnValue,NaN);"# = some false := by kernel_rfl

theorem aFullDay : checked r#"var edge=864E+13;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCSeconds(60*60*24);assert.sameValue(returnValue,NaN);"# = some true := by kernel_rfl

private def cancellation : Objects.Dates.Parts :=
  {year := 1970, month := 0, hour := 3000000000, minute := -180000000000}

theorem sumIsZero : cancellation.makeTime = 0 := by kernel_rfl
theorem largeProducts : cancellation.make = none := by kernel_rfl

theorem initiallyInvalid : checked r#"var edge=864E+13;var date=new Date(edge+1);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = some false := by kernel_rfl

theorem secondValue : checked r#"var edge=864E+13;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);date=new Date(300);returnValue=date.setTime(edge-13);assert.sameValue(returnValue,NaN);"# = some false := by kernel_rfl

theorem notIntegral : checked r#"var edge=86.41e1;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = none := by kernel_rfl

theorem oversized : checked r#"var edge=9.02e15;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = none := by kernel_rfl

theorem forbiddenSuffix : checked r#"var edge=864E+13n;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = none := by kernel_rfl

theorem emptyExponent : checked r#"var edge=864E+;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = none := by kernel_rfl

theorem receiverAlias : checked r#"var date=864E+13;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);assert.sameValue(returnValue,NaN);"# = none := by kernel_rfl

theorem noAssertion : checked r#"var edge=864E+13;var date=new Date(edge);var returnValue;assert.notSameValue(date.getTime(),NaN);returnValue=date.setUTCMilliseconds(7);"# = none := by kernel_rfl

end JsProof.Test262.DateClip.Controls

#print axioms JsProof.Objects.Dates.Parts.exactTime
#print axioms JsProof.Test262.DateClip.Controls.aFullDay
#print axioms JsProof.Test262.DateClip.Controls.sumIsZero
#print axioms JsProof.Test262.DateClip.Controls.largeProducts
#print axioms JsProof.Test262.DateWhole.scaled
#print axioms JsProof.Test262.DateClip.arguments
#print axioms JsProof.Test262.DateClip.action
#print axioms JsProof.Test262.DateClip.sequence
#print axioms JsProof.Test262.DateClip.verified
#print axioms JsProof.Test262.DateClip.realized
#print axioms JsProof.Test262.DateClip.pass
#print axioms JsProof.Test262.DateClip.Controls.beyond
#print axioms JsProof.Test262.DateClip.Controls.moreThanOnce
#print axioms JsProof.Test262.DateClip.Controls.lowerLimit
#print axioms JsProof.Test262.DateClip.Controls.exactLimit
#print axioms JsProof.Test262.DateClip.Controls.initiallyInvalid
#print axioms JsProof.Test262.DateClip.Controls.secondValue
#print axioms JsProof.Test262.DateClip.Controls.notIntegral
#print axioms JsProof.Test262.DateClip.Controls.oversized
#print axioms JsProof.Test262.DateClip.Controls.forbiddenSuffix
#print axioms JsProof.Test262.DateClip.Controls.emptyExponent
#print axioms JsProof.Test262.DateClip.Controls.receiverAlias
#print axioms JsProof.Test262.DateClip.Controls.noAssertion
