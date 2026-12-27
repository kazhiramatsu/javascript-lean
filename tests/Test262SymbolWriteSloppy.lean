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

theorem sloppy_value : checked r#"var s = Symbol(); s.valueOf = 0; assert.sameValue(s.valueOf(),s);"# = some (true,false) := by kernel_rfl

theorem sloppy_toString : checked r#"const s = Symbol("x"); s.toString = 1; assert.sameValue(s.toString(),"Symbol(x)");"# = some (true,false) := by kernel_rfl

theorem sloppy_description : checked r#"const s = Symbol("x"); s.description = "other"; assert.sameValue(s.description,"x");"# = some (true,false) := by kernel_rfl

theorem sloppy_primitive : checked r#"const s = Symbol.match; s[Symbol.toPrimitive] = 0; assert.sameValue(s[Symbol.toPrimitive](),s);"# = some (true,false) := by kernel_rfl

theorem sloppy_result : checked r#"const s = Symbol(); assert.sameValue(s.toString = "x","x");"# = some (true,false) := by kernel_rfl

theorem sloppy_negative_zero : checked r#"const s = Symbol.for("x"); assert.sameValue(s.valueOf = -0, -0);"# = some (true,false) := by kernel_rfl

theorem sloppy_wrong : checked r#"const s = Symbol(); assert.sameValue(s.valueOf = -0, 0);"# = some (false,false) := by kernel_rfl

theorem sloppy_wrong_shadow : checked r#"const s = Symbol("x"); s.valueOf = 0; assert.sameValue(s.valueOf(),0);"# = some (false,false) := by kernel_rfl

end JsProof.Test262.SymbolWrite.Controls

#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_value
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_toString
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_description
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_primitive
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_result
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_negative_zero
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_wrong
#print axioms JsProof.Test262.SymbolWrite.Controls.sloppy_wrong_shadow
