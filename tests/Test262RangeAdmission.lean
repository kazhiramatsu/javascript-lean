import Test262RangeSplit
import Test262Reflexivity

/-! Profile, source, lexical binding, unsupported throw and budget checks.
A negative value may be a supported assertion failure or a refusal.
It never witnesses that a JavaScript implementation must throw. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RangeScripts.Admission

private def accepted (compare : Bool) (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let ss ← parse ts
  return check compare ss

theorem withComparison :
    accepted true r#"assert.compareArray([1].toReversed(),[1]);"# = some true :=
  by kernel_rfl

theorem compareMissing :
    accepted false r#"assert.compareArray([1].toReversed(),[1]);"# = some false :=
  by kernel_rfl

theorem compareExtra :
    accepted true r#"assert.sameValue([1].at(0),1);"# = some false :=
  by kernel_rfl

theorem withoutComparison :
    accepted false r#"assert.sameValue([1].at(0),1);"# = some true :=
  by kernel_rfl

theorem requiresCall :
    accepted false r#"assert.sameValue(1,1);"# = some false :=
  by kernel_rfl

theorem requiresAssertion :
    accepted false r#"var x=[1];x.reverse();"# = some false :=
  by kernel_rfl

theorem unknownBinding :
    accepted false r#"assert.sameValue(x.at(0),1);"# = some false :=
  by kernel_rfl

theorem readBeforeBinding :
    accepted false r#"assert.sameValue(x.at(0),1);let x=[1];"# = some false :=
  by kernel_rfl

theorem updateBeforeBinding :
    accepted false r#"x=[1];let x=[2];assert.sameValue(x.at(0),2);"# = some false :=
  by kernel_rfl

theorem selfInit :
    accepted false r#"let x=x;assert.sameValue([1].at(0),1);"# = some false :=
  by kernel_rfl

theorem methodMissing :
    accepted false r#"var x={0:7,length:1};assert.sameValue(x.at(0),7);"# = some false :=
  by kernel_rfl

theorem tooMuchWork :
    accepted false r#"var x=Array(257);var arr=x.toReversed();assert.sameValue(arr.length,257);"# = some false :=
  by kernel_rfl

theorem tooManyComparisons :
    accepted true r#"var x=Array(257);x.at(0);assert.compareArray(x,x);"# = some false :=
  by kernel_rfl

theorem noFalseThrow :
    accepted false r#"var x=Array(257);assert.throws(TypeError,function(){x.toReversed();});"# = some false :=
  by kernel_rfl

theorem getterThrowsInArgument :
    accepted false r#"var x=[0];Object.defineProperty(x,0,{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){[1].at(x[0]);});"# = some false :=
  by kernel_rfl

theorem overflowBeforeBudget :
    accepted false r#"var obj={length:4294967296};assert.throws(RangeError,function(){[].toReversed.call(obj);});"# = some true :=
  by kernel_rfl

theorem invalidIndexBeforeAllocation :
    accepted false r#"var obj={length:4294967296};assert.throws(RangeError,function(){[].with.call(obj,-Infinity,0);});"# = some true :=
  by kernel_rfl

theorem maxIndex :
    accepted false r#"var obj={length:9007199254740991};obj[9007199254740990]=7;assert.sameValue([].at.call(obj,-1),7);"# = some true :=
  by kernel_rfl

theorem newSizeOverflow :
    accepted false r#"var obj={length:9007199254740991};assert.throws(TypeError,function(){[].toSpliced.call(obj,0,0,1);});"# = some true :=
  by kernel_rfl

end JsProof.Test262.RangeScripts.Admission

#print axioms JsProof.Test262.RangeScripts.Admission.withComparison
#print axioms JsProof.Test262.RangeScripts.Admission.compareMissing
#print axioms JsProof.Test262.RangeScripts.Admission.compareExtra
#print axioms JsProof.Test262.RangeScripts.Admission.withoutComparison
#print axioms JsProof.Test262.RangeScripts.Admission.requiresCall
#print axioms JsProof.Test262.RangeScripts.Admission.requiresAssertion
#print axioms JsProof.Test262.RangeScripts.Admission.unknownBinding
#print axioms JsProof.Test262.RangeScripts.Admission.readBeforeBinding
#print axioms JsProof.Test262.RangeScripts.Admission.updateBeforeBinding
#print axioms JsProof.Test262.RangeScripts.Admission.selfInit
#print axioms JsProof.Test262.RangeScripts.Admission.methodMissing
#print axioms JsProof.Test262.RangeScripts.Admission.tooMuchWork
#print axioms JsProof.Test262.RangeScripts.Admission.tooManyComparisons
#print axioms JsProof.Test262.RangeScripts.Admission.noFalseThrow
#print axioms JsProof.Test262.RangeScripts.Admission.getterThrowsInArgument
#print axioms JsProof.Test262.RangeScripts.Admission.overflowBeforeBudget
#print axioms JsProof.Test262.RangeScripts.Admission.invalidIndexBeforeAllocation
#print axioms JsProof.Test262.RangeScripts.Admission.maxIndex
#print axioms JsProof.Test262.RangeScripts.Admission.newSizeOverflow
