import Test262DateFailure
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFailure.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem stopsBeforeCounter : checked r#"var date=new Date(712);var callCount=0;var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};var counter={valueOf:function(){callCount+=1;}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj,counter);});assert.sameValue(date.getTime(),originalValue);assert.sameValue(callCount,0);"# = some true := by kernel_rfl

theorem ignoresExtra : checked r#"var date=new Date(712);var callCount=0;var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};var counter={valueOf:function(){callCount+=1;}};assert.throws(Test262Error,function(){date.setUTCMinutes(obj,counter,counter,counter,counter);});assert.sameValue(date.getTime(),originalValue);assert.sameValue(callCount,0);"# = some true := by kernel_rfl

theorem lastArgument : checked r#"var date=new Date(712);var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj);});assert.sameValue(date.getTime(),originalValue);"# = some true := by kernel_rfl

theorem firstArgument : checked r#"var date=new Date(712);var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){date.setTime(obj);});assert.sameValue(date.getTime(),originalValue);"# = some true := by kernel_rfl

theorem observedChange : checked r#"var date=new Date(712);var callCount=0;var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};var counter={valueOf:function(){callCount+=1;}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj,counter);});assert.sameValue(date.getTime(),originalValue);assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem excessArgument : checked r#"var date=new Date(712);var callCount=0;var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};var counter={valueOf:function(){callCount+=1;}};assert.throws(Test262Error,function(){date.setTime(7,obj,counter);});assert.sameValue(date.getTime(),originalValue);assert.sameValue(callCount,0);"# = some false := by kernel_rfl

theorem wrongClass : checked r#"var date=new Date(712);var callCount=0;var originalValue=date.getTime();var obj={valueOf:function(){throw new TypeError();}};var counter={valueOf:function(){callCount+=1;}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj,counter);});assert.sameValue(date.getTime(),originalValue);assert.sameValue(callCount,0);"# = none := by kernel_rfl

theorem noCounter : checked r#"var date=new Date(712);var callCount=0;var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};var counter={valueOf:function(){callCount+=1;}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj);});assert.sameValue(date.getTime(),originalValue);assert.sameValue(callCount,0);"# = none := by kernel_rfl

theorem throwLine : checked r#"var date=new Date(712);var originalValue=date.getTime();var obj={valueOf:function(){throw /*
*/ new Test262Error();}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj);});assert.sameValue(date.getTime(),originalValue);"# = none := by kernel_rfl

theorem differentDate : checked r#"var date=new Date(712);var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){other.setUTCMinutes(7,obj);});assert.sameValue(date.getTime(),originalValue);"# = none := by kernel_rfl

theorem noCheck : checked r#"var date=new Date(712);var originalValue=date.getTime();var obj={valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){date.setUTCMinutes(7,obj);});"# = none := by kernel_rfl

end JsProof.Test262.DateFailure.Controls

#print axioms JsProof.Objects.Dates.Converts.thenThrow
#print axioms JsProof.Objects.Dates.stops_at_throw
#print axioms JsProof.Test262.DateFailure.prepare
#print axioms JsProof.Test262.DateFailure.caught
#print axioms JsProof.Test262.DateFailure.raises
#print axioms JsProof.Test262.DateFailure.numbers
#print axioms JsProof.Test262.DateFailure.stopped
#print axioms JsProof.Test262.DateFailure.verified
#print axioms JsProof.Test262.DateFailure.pass
#print axioms JsProof.Test262.DateFailure.realized
#print axioms JsProof.Test262.DateFailure.Controls.stopsBeforeCounter
#print axioms JsProof.Test262.DateFailure.Controls.ignoresExtra
#print axioms JsProof.Test262.DateFailure.Controls.lastArgument
#print axioms JsProof.Test262.DateFailure.Controls.firstArgument
#print axioms JsProof.Test262.DateFailure.Controls.observedChange
#print axioms JsProof.Test262.DateFailure.Controls.excessArgument
#print axioms JsProof.Test262.DateFailure.Controls.wrongClass
#print axioms JsProof.Test262.DateFailure.Controls.noCounter
#print axioms JsProof.Test262.DateFailure.Controls.throwLine
#print axioms JsProof.Test262.DateFailure.Controls.differentDate
#print axioms JsProof.Test262.DateFailure.Controls.noCheck
