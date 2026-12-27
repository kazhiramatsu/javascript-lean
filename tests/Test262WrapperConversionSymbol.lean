import Test262WrapperConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WrapperConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem symbol_default : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert(Object(Symbol.iterator)==Symbol.iterator);"# = some true := by kernel_rfl

theorem symbol_undefined : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:undefined}); assert.sameValue(`${Object(Symbol())}`,"Symbol()");"# = some true := by kernel_rfl

theorem symbol_number : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.throws(TypeError,()=>{+Object(Symbol());});"# = some true := by kernel_rfl

theorem symbol_relational : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:undefined}); assert.throws(TypeError,()=>{Object(Symbol())<="";});"# = some true := by kernel_rfl

theorem symbol_key : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue({"Symbol()":3}[Object(Symbol())],3);"# = some true := by kernel_rfl

theorem symbol_replaced : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:undefined}); assert.sameValue(Object(Symbol())=="Symbol()",false);"# = some true := by kernel_rfl

theorem symbol_wrong : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue(Object(Symbol())=="Symbol()",true);"# = some false := by kernel_rfl

theorem symbol_wrong_key : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:null}); assert.sameValue({"Symbol()":3}[Object(Symbol())],4);"# = some false := by kernel_rfl

theorem symbol_wrong_hint : checked r#"Object.defineProperty(Symbol.prototype,Symbol.toPrimitive,{value:undefined}); assert.sameValue(`${Object(Symbol())}`,"undefined");"# = some false := by kernel_rfl

end JsProof.Test262.WrapperConversion.Controls

#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_default
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_undefined
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_number
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_relational
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_key
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_replaced
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_wrong
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_wrong_key
#print axioms JsProof.Test262.WrapperConversion.Controls.symbol_wrong_hint
