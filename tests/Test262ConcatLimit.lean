import Test262ConcatSplit
import Test262Reflexivity

/-! Profile, source, lexical binding, unsupported throw and budget checks.
A negative value may be a supported assertion failure or a refusal.
It never witnesses that a JavaScript implementation must throw. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ConcatScripts.Limit

private def accepted (compare : Bool) (source : String) : Option Bool := do
  let .ok ts := lexAll source | none
  let ss ← parse ts
  return check compare ss

theorem below :
    accepted false r#"var y=[0];var x={length:4294967295,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],1);"# = some true :=
  by kernel_rfl

theorem belowSkipped :
    accepted false r#"var y=[0];var x={length:4294967295,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],0);"# = some false :=
  by kernel_rfl

theorem atLimit :
    accepted false r#"var y=[0];var x={length:4294967296,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],1);"# = some true :=
  by kernel_rfl

theorem atLimitSkipped :
    accepted false r#"var y=[0];var x={length:4294967296,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],0);"# = some false :=
  by kernel_rfl

theorem above :
    accepted false r#"var y=[0];var x={length:4294967297,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],1);"# = some true :=
  by kernel_rfl

theorem aboveSkipped :
    accepted false r#"var y=[0];var x={length:4294967297,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],0);"# = some false :=
  by kernel_rfl

theorem safe :
    accepted false r#"var y=[0];var x={length:9007199254740991,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],1);"# = some true :=
  by kernel_rfl

theorem safeSkipped :
    accepted false r#"var y=[0];var x={length:9007199254740991,get 0(){y[0]=1;throw new RangeError();}};x[Symbol.isConcatSpreadable]=true;assert.throws(RangeError,function(){[].concat(x);});assert.sameValue(y[0],0);"# = some false :=
  by kernel_rfl

theorem hugeFirst :
    accepted false r#"var y=[0];var x={length:Number.MAX_SAFE_INTEGER,get 0(){y[0]=1;throw new Test262Error();}};x[Symbol.isConcatSpreadable]=true;assert.throws(Test262Error,function(){[].concat(x);});assert.sameValue(y[0],1);"# = some true :=
  by kernel_rfl

theorem hugeFirstSkipped :
    accepted false r#"var y=[0];var x={length:Number.MAX_SAFE_INTEGER,get 0(){y[0]=1;throw new Test262Error();}};x[Symbol.isConcatSpreadable]=true;assert.throws(Test262Error,function(){[].concat(x);});assert.sameValue(y[0],0);"# = some false :=
  by kernel_rfl

theorem noFalseThrow :
    accepted false r#"var x=Array(257);assert.throws(TypeError,function(){[].concat(x);});"# = some false :=
  by kernel_rfl

theorem noTruncatedReturn :
    accepted false r#"var x=Array(257);var arr=x.concat();assert.sameValue(arr.length,257);"# = some false :=
  by kernel_rfl

theorem speciesConflict :
    accepted false r#"var x=[];x.constructor[Symbol.species]=null;var arr=x.concat();assert.sameValue(arr.length,0);"# = some false :=
  by kernel_rfl

theorem wrongProfile :
    accepted false r#"assert.compareArray([0].concat(),[0]);"# = some false :=
  by kernel_rfl

theorem correctProfile :
    accepted true r#"assert.compareArray([0].concat(),[0]);"# = some true :=
  by kernel_rfl

theorem noCall :
    accepted false r#"assert.sameValue(1,1);"# = some false :=
  by kernel_rfl

theorem noObservation :
    accepted false r#"[].concat(1);"# = some false :=
  by kernel_rfl

end JsProof.Test262.ConcatScripts.Limit

#print axioms JsProof.Test262.ConcatScripts.Limit.below
#print axioms JsProof.Test262.ConcatScripts.Limit.belowSkipped
#print axioms JsProof.Test262.ConcatScripts.Limit.atLimit
#print axioms JsProof.Test262.ConcatScripts.Limit.atLimitSkipped
#print axioms JsProof.Test262.ConcatScripts.Limit.above
#print axioms JsProof.Test262.ConcatScripts.Limit.aboveSkipped
#print axioms JsProof.Test262.ConcatScripts.Limit.safe
#print axioms JsProof.Test262.ConcatScripts.Limit.safeSkipped
#print axioms JsProof.Test262.ConcatScripts.Limit.hugeFirst
#print axioms JsProof.Test262.ConcatScripts.Limit.hugeFirstSkipped
#print axioms JsProof.Test262.ConcatScripts.Limit.noFalseThrow
#print axioms JsProof.Test262.ConcatScripts.Limit.noTruncatedReturn
#print axioms JsProof.Test262.ConcatScripts.Limit.speciesConflict
#print axioms JsProof.Test262.ConcatScripts.Limit.wrongProfile
#print axioms JsProof.Test262.ConcatScripts.Limit.correctProfile
#print axioms JsProof.Test262.ConcatScripts.Limit.noCall
#print axioms JsProof.Test262.ConcatScripts.Limit.noObservation
