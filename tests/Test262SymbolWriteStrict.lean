import Test262SymbolWrite
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolWrite.Controls

private def checked (source : String) : Option (Bool × Bool) :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check false ss, check true ss)
    | none => none
  | .error _ => none

theorem strict_value : checked r#"var s = Symbol(); assert.throws(TypeError, function(){s.valueOf = 0;});"# = some (false,true) := by kernel_rfl

theorem strict_toString : checked r#"var s = Symbol("x"); assert.throws(TypeError, function(){s.toString = 1;}); assert.sameValue(s.toString(), "Symbol(x)");"# = some (false,true) := by kernel_rfl

theorem strict_description : checked r#"const s = Symbol.for("x"); assert.throws(TypeError, function(){s.description = "new";}); assert.sameValue(s.description,"x");"# = some (false,true) := by kernel_rfl

theorem strict_primitive : checked r#"const s = Symbol.iterator; assert.throws(TypeError, function(){s[Symbol.toPrimitive] = true;}); assert.sameValue(s[Symbol.toPrimitive](),s);"# = some (false,true) := by kernel_rfl

theorem strict_twice : checked r#"const s = Symbol("x"); assert.throws(TypeError,function(){s.toString = false;}); assert.throws(TypeError,function(){s.valueOf = null;});"# = some (false,true) := by kernel_rfl

theorem strict_wrong : checked r#"const s = Symbol("x"); assert.throws(TypeError,function(){s.toString = false;}); assert.sameValue(s.toString(),"false");"# = some (false,false) := by kernel_rfl

end JsProof.Test262.SymbolWrite.Controls

#print axioms JsProof.Test262.SymbolWrite.Controls.strict_value
#print axioms JsProof.Test262.SymbolWrite.Controls.strict_toString
#print axioms JsProof.Test262.SymbolWrite.Controls.strict_description
#print axioms JsProof.Test262.SymbolWrite.Controls.strict_primitive
#print axioms JsProof.Test262.SymbolWrite.Controls.strict_twice
#print axioms JsProof.Test262.SymbolWrite.Controls.strict_wrong
