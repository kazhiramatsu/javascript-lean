import Test262RegExpFlagError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_boundName : accepted "function TypeError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){throw new TypeError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(TypeError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_arg : accepted "function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(other==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_loose : accepted "function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName=='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_newResult : accepted "function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return other;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_notAccessor : accepted "function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{value(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_extra : accepted "function OuterError(){}var config={[Symbol.toPrimitive](typeName){if(typeName==='string'){print();throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_noSymbol : accepted "function OuterError(){}var config={[Symbol.match](typeName){if(typeName==='string'){throw new OuterError();}throw new Test262Error('hint');},get toString(){throw new Test262Error('guard');},get valueOf(){throw new Test262Error('guard');}};var token=/q+/y;Object.defineProperties(token,{flags:{get(){return config;}},global:{get(){throw new Test262Error('guard');}},unicode:{get(){throw new Test262Error('guard');}}});assert.throws(OuterError,function(){token[Symbol.match]('zz');},'caught');" = false := by kernel_rfl

theorem excluded_nonassert : accepted "function OuterError(){}var box={get flags(){throw new OuterError();},get global(){throw new Test262Error('guard');},get unicode(){throw new Test262Error('guard');}};assert.sameValue(OuterError,function(){RegExp.prototype[Symbol.replace].call(box);},'caught');" = false := by kernel_rfl

theorem excluded_after : accepted "function OuterError(){}var box={get flags(){throw new OuterError();},get global(){throw new Test262Error('guard');},get unicode(){throw new Test262Error('guard');}};assert.throws(OuterError,function(){RegExp.prototype[Symbol.replace].call(box);},'caught');box=4;" = false := by kernel_rfl

theorem excluded_line : accepted "function OuterError(){}var box={get flags(){throw\nnew OuterError();},get global(){throw new Test262Error('guard');},get unicode(){throw new Test262Error('guard');}};assert.throws(OuterError,function(){RegExp.prototype[Symbol.replace].call(box);},'caught');" = false := by kernel_rfl

end JsProof.Test262.RegExpFlagError.Boundary

#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_boundName
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_arg
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_newResult
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_notAccessor
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_noSymbol
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_nonassert
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_after
#print axioms JsProof.Test262.RegExpFlagError.Boundary.excluded_line
