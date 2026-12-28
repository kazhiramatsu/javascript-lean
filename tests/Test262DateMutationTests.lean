import Test262DateMutation
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateMutation.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem preservesClock : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(24*60*60*1000);return 9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,1);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),4);assert.sameValue(dt.getUTCMilliseconds(),1);"# = some true := by kernel_rfl

theorem overwritesDate : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(24*60*60*1000);return 9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,1);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),0);assert.sameValue(dt.getUTCMilliseconds(),0);"# = some false := by kernel_rfl

theorem readsBefore : checked r#"var dt=new Date(NaN);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(-750);return 13;}};var result=dt.setUTCSeconds(value);assert.sameValue(valueOfCalled,1);assert.sameValue(result,NaN);assert.sameValue(dt.getTime(),-750);"# = some true := by kernel_rfl

theorem invalidStillMutates : checked r#"var dt=new Date(NaN);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(-750);return 13;}};var result=dt.setUTCSeconds(value);assert.sameValue(valueOfCalled,1);assert.sameValue(result,NaN);assert.sameValue(dt.getTime(),0);"# = some false := by kernel_rfl

theorem calledOnce : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(24*60*60*1000);return 9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,2);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),4);assert.sameValue(dt.getUTCMilliseconds(),1);"# = some false := by kernel_rfl

theorem nestedInvalid : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(NaN);return 9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,1);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),4);assert.sameValue(dt.getUTCMilliseconds(),1);"# = some true := by kernel_rfl

theorem postfixBreak : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled/*
*/++;dt.setTime(24*60*60*1000);return 9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,1);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),4);assert.sameValue(dt.getUTCMilliseconds(),1);"# = none := by kernel_rfl

theorem returnLine : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;dt.setTime(24*60*60*1000);return
9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,1);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),4);assert.sameValue(dt.getUTCMilliseconds(),1);"# = none := by kernel_rfl

theorem wrongTarget : checked r#"var dt=new Date(0);dt.setUTCHours(4,3,2,1);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;other.setTime(24*60*60*1000);return 9;}};var result=dt.setUTCFullYear(value);assert.sameValue(valueOfCalled,1);assert.notSameValue(result,NaN);assert.sameValue(result,dt.getTime());assert.sameValue(dt.getUTCFullYear(),9);assert.sameValue(dt.getUTCHours(),4);assert.sameValue(dt.getUTCMilliseconds(),1);"# = none := by kernel_rfl

theorem emptyBody : checked r#"var dt=new Date(NaN);var valueOfCalled=0;var value={valueOf(){valueOfCalled++;return 13;}};var result=dt.setUTCSeconds(value);assert.sameValue(valueOfCalled,1);assert.sameValue(result,NaN);assert.sameValue(dt.getTime(),-750);"# = none := by kernel_rfl

end JsProof.Test262.DateMutation.Controls

#print axioms JsProof.Objects.Dates.converted
#print axioms JsProof.Objects.Dates.Converts.unique
#print axioms JsProof.Objects.Dates.Update.run
#print axioms JsProof.Objects.Dates.Update.unique
#print axioms JsProof.Objects.Dates.overwrites_inner_update
#print axioms JsProof.Objects.Dates.leaves_inner_update
#print axioms JsProof.Objects.Dates.numeric_many
#print axioms JsProof.Test262.DateHook.applied
#print axioms JsProof.Test262.DateMutation.verified
#print axioms JsProof.Test262.DateMutation.pass
#print axioms JsProof.Test262.DateMutation.realized
#print axioms JsProof.Test262.DateMutation.Controls.preservesClock
#print axioms JsProof.Test262.DateMutation.Controls.overwritesDate
#print axioms JsProof.Test262.DateMutation.Controls.readsBefore
#print axioms JsProof.Test262.DateMutation.Controls.invalidStillMutates
#print axioms JsProof.Test262.DateMutation.Controls.calledOnce
#print axioms JsProof.Test262.DateMutation.Controls.nestedInvalid
#print axioms JsProof.Test262.DateMutation.Controls.postfixBreak
#print axioms JsProof.Test262.DateMutation.Controls.returnLine
#print axioms JsProof.Test262.DateMutation.Controls.wrongTarget
#print axioms JsProof.Test262.DateMutation.Controls.emptyBody
