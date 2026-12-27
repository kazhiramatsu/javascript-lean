import Test262Join
import Test262Reflexivity

/-! Large array-like receiver controls under the execution relation.
The local engine probes are kept separate from Test262. A false check
may be a refusal, including exhaustion of the bounded call depth. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JoinScripts.Limits

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem belowSeparator : checked "var y=[0];var x={get length(){y[0]=1;return 4294967295;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(Error,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],2);" = some true := by kernel_rfl

theorem belowSeparatorEarly : checked "var y=[0];var x={get length(){y[0]=1;return 4294967295;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem belowGetter : checked "var y=[0];var x={get length(){y[0]=1;return 4294967295;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(RangeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],3);" = some true := by kernel_rfl

theorem belowGetterEarly : checked "var y=[0];var x={get length(){y[0]=1;return 4294967295;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem atLimitSeparator : checked "var y=[0];var x={get length(){y[0]=1;return 4294967296;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(Error,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],2);" = some true := by kernel_rfl

theorem atLimitSeparatorEarly : checked "var y=[0];var x={get length(){y[0]=1;return 4294967296;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem atLimitGetter : checked "var y=[0];var x={get length(){y[0]=1;return 4294967296;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(RangeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],3);" = some true := by kernel_rfl

theorem atLimitGetterEarly : checked "var y=[0];var x={get length(){y[0]=1;return 4294967296;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem aboveSeparator : checked "var y=[0];var x={get length(){y[0]=1;return 4294967297;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(Error,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],2);" = some true := by kernel_rfl

theorem aboveSeparatorEarly : checked "var y=[0];var x={get length(){y[0]=1;return 4294967297;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem aboveGetter : checked "var y=[0];var x={get length(){y[0]=1;return 4294967297;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(RangeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],3);" = some true := by kernel_rfl

theorem aboveGetterEarly : checked "var y=[0];var x={get length(){y[0]=1;return 4294967297;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem safeSeparator : checked "var y=[0];var x={get length(){y[0]=1;return Number.MAX_SAFE_INTEGER;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(Error,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],2);" = some true := by kernel_rfl

theorem safeSeparatorEarly : checked "var y=[0];var x={get length(){y[0]=1;return Number.MAX_SAFE_INTEGER;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;throw new Error();}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem safeGetter : checked "var y=[0];var x={get length(){y[0]=1;return Number.MAX_SAFE_INTEGER;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(RangeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],3);" = some true := by kernel_rfl

theorem safeGetterEarly : checked "var y=[0];var x={get length(){y[0]=1;return Number.MAX_SAFE_INTEGER;},get 0(){y[0]=3;throw new RangeError();}};var obj={toString(){y[0]=2;return '';}};assert.throws(TypeError,function(){Array.prototype.join.call(x,obj);});assert.sameValue(y[0],1);" = some false := by kernel_rfl

theorem shortBudget : checked "var x=Array(257);assert.throws(TypeError,function(){x.join();});" = some false := by kernel_rfl

theorem noShortAnswer : checked "var x=Array(257);assert.sameValue(x.join(''),'');" = some false := by kernel_rfl

theorem smallEnough : checked "var x=Array(8);assert.sameValue(x.join(''),'');" = some true := by kernel_rfl

theorem noObservation : checked "var x=[];x.join();" = some false := by kernel_rfl

theorem noMethod : checked "assert.sameValue(1,1);" = some false := by kernel_rfl

theorem cycle : checked "var x=[];x[0]=x;assert.sameValue(x.join(),'');" = some false := by kernel_rfl

theorem noCycleException : checked "var x=[];x[0]=x;assert.throws(TypeError,function(){x.toString();});" = some false := by kernel_rfl

theorem nonIntrinsic : checked "var x=[1];x.join=function(){return 3;};assert.sameValue(x.join(),3);" = some false := by kernel_rfl

theorem argumentFailure : checked "var x=[0];Object.defineProperty(x,0,{get(){throw new RangeError();}});assert.throws(RangeError,function(){[].join(x[0]);});" = some false := by kernel_rfl

theorem nullAsi0 : checked "var x=null\nif (x!==null){throw new Test262Error('guard');}assert.sameValue([x].join(),'');" = some true := by kernel_rfl

theorem nullAsi0Wrong : checked "var x=null\nif (x!==null){throw new Test262Error('guard');}assert.sameValue([x].join(),'null');" = some false := by kernel_rfl

theorem nullAsi1 : checked "var x=null\rif (x!==null){throw new Test262Error('guard');}assert.sameValue([x].join(),'');" = some true := by kernel_rfl

theorem nullAsi1Wrong : checked "var x=null\rif (x!==null){throw new Test262Error('guard');}assert.sameValue([x].join(),'null');" = some false := by kernel_rfl

theorem nullAsi2 : checked "var x=null\r\nif (x!==null){throw new Test262Error('guard');}assert.sameValue([x].join(),'');" = some true := by kernel_rfl

theorem nullAsi2Wrong : checked "var x=null\r\nif (x!==null){throw new Test262Error('guard');}assert.sameValue([x].join(),'null');" = some false := by kernel_rfl

end JsProof.Test262.JoinScripts.Limits

#print axioms JsProof.Test262.JoinScripts.Limits.belowSeparator
#print axioms JsProof.Test262.JoinScripts.Limits.belowSeparatorEarly
#print axioms JsProof.Test262.JoinScripts.Limits.belowGetter
#print axioms JsProof.Test262.JoinScripts.Limits.belowGetterEarly
#print axioms JsProof.Test262.JoinScripts.Limits.atLimitSeparator
#print axioms JsProof.Test262.JoinScripts.Limits.atLimitSeparatorEarly
#print axioms JsProof.Test262.JoinScripts.Limits.atLimitGetter
#print axioms JsProof.Test262.JoinScripts.Limits.atLimitGetterEarly
#print axioms JsProof.Test262.JoinScripts.Limits.aboveSeparator
#print axioms JsProof.Test262.JoinScripts.Limits.aboveSeparatorEarly
#print axioms JsProof.Test262.JoinScripts.Limits.aboveGetter
#print axioms JsProof.Test262.JoinScripts.Limits.aboveGetterEarly
#print axioms JsProof.Test262.JoinScripts.Limits.safeSeparator
#print axioms JsProof.Test262.JoinScripts.Limits.safeSeparatorEarly
#print axioms JsProof.Test262.JoinScripts.Limits.safeGetter
#print axioms JsProof.Test262.JoinScripts.Limits.safeGetterEarly
#print axioms JsProof.Test262.JoinScripts.Limits.shortBudget
#print axioms JsProof.Test262.JoinScripts.Limits.noShortAnswer
#print axioms JsProof.Test262.JoinScripts.Limits.smallEnough
#print axioms JsProof.Test262.JoinScripts.Limits.noObservation
#print axioms JsProof.Test262.JoinScripts.Limits.noMethod
#print axioms JsProof.Test262.JoinScripts.Limits.cycle
#print axioms JsProof.Test262.JoinScripts.Limits.noCycleException
#print axioms JsProof.Test262.JoinScripts.Limits.nonIntrinsic
#print axioms JsProof.Test262.JoinScripts.Limits.argumentFailure
#print axioms JsProof.Test262.JoinScripts.Limits.nullAsi0
#print axioms JsProof.Test262.JoinScripts.Limits.nullAsi0Wrong
#print axioms JsProof.Test262.JoinScripts.Limits.nullAsi1
#print axioms JsProof.Test262.JoinScripts.Limits.nullAsi1Wrong
#print axioms JsProof.Test262.JoinScripts.Limits.nullAsi2
#print axioms JsProof.Test262.JoinScripts.Limits.nullAsi2Wrong
