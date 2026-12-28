import Test262DateValue
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096
set_option maxRecDepth 24000

namespace JsProof.Test262.DateValue.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem recordedCall : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);"# = some true := by kernel_rfl

theorem convertedScalars : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);returnValue=date.setTime("  +00560.0e-1 ");assert.sameValue(returnValue,56);returnValue=date.setTime(false);assert.sameValue(returnValue,0);returnValue=date.setTime(true);assert.sameValue(returnValue,1);returnValue=date.setTime(null);assert.sameValue(returnValue,0);returnValue=date.setTime();assert.sameValue(returnValue,NaN);"# = some true := by kernel_rfl

theorem actualUndefined : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);returnValue=date.setTime("  +00560.0e-1 ");assert.sameValue(returnValue,56);returnValue=date.setTime(false);assert.sameValue(returnValue,0);returnValue=date.setTime(true);assert.sameValue(returnValue,1);returnValue=date.setTime(null);assert.sameValue(returnValue,0);returnValue=date.setTime(undefined);assert.sameValue(returnValue,NaN);"# = some true := by kernel_rfl

theorem newReceiver : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,new Date(4013).getTime());"# = some true := by kernel_rfl

theorem wrongReceiverTime : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4012);"# = some false := by kernel_rfl

theorem wrongLength : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,1);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);"# = some false := by kernel_rfl

theorem notTwice : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,2);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);"# = some false := by kernel_rfl

theorem stringExponent : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);returnValue=date.setTime("  +00560.0e+0 ");assert.sameValue(returnValue,56);returnValue=date.setTime(false);assert.sameValue(returnValue,0);returnValue=date.setTime(true);assert.sameValue(returnValue,1);returnValue=date.setTime(null);assert.sameValue(returnValue,0);returnValue=date.setTime();assert.sameValue(returnValue,NaN);"# = some false := by kernel_rfl

theorem noArgObject : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);"# = none := by kernel_rfl

theorem differentThis : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=date;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);"# = none := by kernel_rfl

theorem forbiddenLine : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return/*
*/13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);"# = none := by kernel_rfl

theorem unexpectedCall : checked r#"var date=new Date(52);var callCount=0;var arg={valueOf:function(){args=arguments;thisValue=this;callCount+=1;return 13;}};var args,thisValue,returnValue;returnValue=date.setUTCSeconds(4,arg);assert.sameValue(callCount,1);assert.sameValue(args.length,0);assert.sameValue(thisValue,arg);assert.sameValue(returnValue,4013);arg.valueOf();"# = none := by kernel_rfl

end JsProof.Test262.DateValue.Controls

#print axioms JsProof.Test262.DateValue.applied
#print axioms JsProof.Test262.DateValue.convertedArg
#print axioms JsProof.Test262.DateValue.captured
#print axioms JsProof.Test262.DateValue.preserved
#print axioms JsProof.Test262.DateValue.initial
#print axioms JsProof.Test262.DateValue.action
#print axioms JsProof.Test262.DateValue.sequence
#print axioms JsProof.Test262.DateValue.verified
#print axioms JsProof.Test262.DateValue.realized
#print axioms JsProof.Test262.DateValue.pass
#print axioms JsProof.Test262.DateValue.Controls.recordedCall
#print axioms JsProof.Test262.DateValue.Controls.convertedScalars
#print axioms JsProof.Test262.DateValue.Controls.actualUndefined
#print axioms JsProof.Test262.DateValue.Controls.newReceiver
#print axioms JsProof.Test262.DateValue.Controls.wrongReceiverTime
#print axioms JsProof.Test262.DateValue.Controls.wrongLength
#print axioms JsProof.Test262.DateValue.Controls.notTwice
#print axioms JsProof.Test262.DateValue.Controls.stringExponent
#print axioms JsProof.Test262.DateValue.Controls.noArgObject
#print axioms JsProof.Test262.DateValue.Controls.differentThis
#print axioms JsProof.Test262.DateValue.Controls.forbiddenLine
#print axioms JsProof.Test262.DateValue.Controls.unexpectedCall
