import Test262RegExpFlagError
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFlagError.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem cast_match : checked r#"function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');"# = some true := by kernel_rfl

theorem cast_replace : checked r#"function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.replace]('zz');},'caught');"# = some true := by kernel_rfl

theorem cast_reversed : checked r#"function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='number'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(Test262Error,function(){token[Symbol.replace]('zz');},'caught');"# = some true := by kernel_rfl

theorem cast_default : checked r#"function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='default'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');"# = some false := by kernel_rfl

theorem cast_wrong : checked r#"function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(Test262Error,function(){token[Symbol.replace]('zz');},'caught');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpFlagError.Controls

#print axioms JsProof.Test262.RegExpFlagError.Controls.cast_match
#print axioms JsProof.Test262.RegExpFlagError.Controls.cast_replace
#print axioms JsProof.Test262.RegExpFlagError.Controls.cast_reversed
#print axioms JsProof.Test262.RegExpFlagError.Controls.cast_default
#print axioms JsProof.Test262.RegExpFlagError.Controls.cast_wrong
