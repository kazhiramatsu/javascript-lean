import Test262DateBrand
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateBrand.Controls

private def checked (body : String) : Option Bool := do
  let .ok ts := TemporalLex.lexAll body | none
  return check (← parse ts)

theorem inspectsArgument : checked r#"var setUTCHours=Date.prototype.setUTCHours;var callCount=0;var arg={valueOf:function(){callCount+=1;return 1;}};var args=(function(){return arguments;}());assert.sameValue(typeof setUTCHours,"function");assert.throws(TypeError,function(){setUTCHours.call(args,arg);});assert.throws(TypeError,function(){setUTCHours.call([],arg);});assert.sameValue(callCount,0);"# = some true := by kernel_rfl

theorem primitiveOrSymbol : checked r#"var getTime=Date.prototype.getTime;var symbol=Symbol();assert.sameValue(typeof getTime,"function");assert.throws(TypeError,function(){getTime.call(symbol);});assert.throws(TypeError,function(){getTime.call(null);});"# = some true := by kernel_rfl

theorem counterMismatch : checked r#"var setUTCHours=Date.prototype.setUTCHours;var callCount=0;var arg={valueOf:function(){callCount+=1;return 1;}};var args=(function(){return arguments;}());assert.sameValue(typeof setUTCHours,"function");assert.throws(TypeError,function(){setUTCHours.call(args,arg);});assert.throws(TypeError,function(){setUTCHours.call([],arg);});assert.sameValue(callCount,1);"# = some false := by kernel_rfl

theorem methodType : checked r#"var getTime=Date.prototype.getTime;var symbol=Symbol();assert.sameValue(typeof getTime,"object");assert.throws(TypeError,function(){getTime.call(symbol);});assert.throws(TypeError,function(){getTime.call(null);});"# = some false := by kernel_rfl

theorem missingArgument : checked r#"var setUTCHours=Date.prototype.setUTCHours;var callCount=0;var arg={valueOf:function(){callCount+=1;return 1;}};var args=(function(){return arguments;}());assert.sameValue(typeof setUTCHours,"function");assert.throws(TypeError,function(){setUTCHours.call(args,arg);});assert.throws(TypeError,function(){setUTCHours.call([]);});assert.sameValue(callCount,0);"# = none := by kernel_rfl

theorem commentLineBreak : checked r#"var setUTCHours=Date.prototype.setUTCHours;var callCount=0;var arg={valueOf:function(){callCount+=1;return 1;}};var args=(function(){return/*
*/arguments;}());assert.sameValue(typeof setUTCHours,"function");assert.throws(TypeError,function(){setUTCHours.call(args,arg);});assert.throws(TypeError,function(){setUTCHours.call([],arg);});assert.sameValue(callCount,0);"# = none := by kernel_rfl

theorem absentMethod : checked r#"var setUTCDay=Date.prototype.setUTCDay;var callCount=0;var arg={valueOf:function(){callCount+=1;return 1;}};var args=(function(){return arguments;}());assert.sameValue(typeof setUTCDay,"function");assert.throws(TypeError,function(){setUTCDay.call(args,arg);});assert.throws(TypeError,function(){setUTCDay.call([],arg);});assert.sameValue(callCount,0);"# = none := by kernel_rfl

theorem extraCall : checked r#"var getTime=Date.prototype.getTime;var symbol=Symbol();assert.sameValue(typeof getTime,"function");assert.throws(TypeError,function(){getTime.call(symbol);});assert.throws(TypeError,function(){getTime.call(null);});getTime();"# = none := by kernel_rfl

end JsProof.Test262.DateBrand.Controls

#print axioms JsProof.Objects.Dates.rejected_iff
#print axioms JsProof.Objects.Dates.accepted
#print axioms JsProof.Objects.Dates.Method.roundtrip
#print axioms JsProof.Test262.DateBrand.verified
#print axioms JsProof.Test262.DateBrand.realized
#print axioms JsProof.Test262.DateBrand.pass
#print axioms JsProof.Test262.DateBrand.skips_counting
#print axioms JsProof.Test262.DateBrand.Controls.inspectsArgument
#print axioms JsProof.Test262.DateBrand.Controls.primitiveOrSymbol
#print axioms JsProof.Test262.DateBrand.Controls.counterMismatch
#print axioms JsProof.Test262.DateBrand.Controls.methodType
#print axioms JsProof.Test262.DateBrand.Controls.missingArgument
#print axioms JsProof.Test262.DateBrand.Controls.commentLineBreak
#print axioms JsProof.Test262.DateBrand.Controls.absentMethod
#print axioms JsProof.Test262.DateBrand.Controls.extraCall
