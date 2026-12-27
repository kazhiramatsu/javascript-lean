import Test262SymbolMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem description_name : checked r#"assert.sameValue(Symbol.match.description, "Symbol.match");"# = some true := by kernel_rfl

theorem description_undefined : checked r#"const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,"description").get; assert.sameValue(getter.call(Object(Symbol())), undefined);"# = some true := by kernel_rfl

theorem description_empty : checked r#"const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,"description").get; assert.sameValue(getter.call(Symbol("")), "");"# = some true := by kernel_rfl

theorem description_missing : checked r#"assert.sameValue(Object(Symbol("x")).hasOwnProperty("description"), false);"# = some true := by kernel_rfl

theorem description_reject : checked r#"assert.throws(TypeError, function() { Symbol.prototype.description; });"# = some true := by kernel_rfl

theorem description_wrong : checked r#"const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,"description").get; assert.sameValue(getter.call(Symbol()), "");"# = some false := by kernel_rfl

theorem description_own : checked r#"assert.sameValue(Symbol("a").hasOwnProperty("description"), true);"# = some false := by kernel_rfl

theorem description_wrong_key : checked r#"assert.sameValue(Symbol.for("x").description, "y");"# = some false := by kernel_rfl

end JsProof.Test262.SymbolMethod.Controls

#print axioms JsProof.Test262.SymbolMethod.Controls.description_name
#print axioms JsProof.Test262.SymbolMethod.Controls.description_undefined
#print axioms JsProof.Test262.SymbolMethod.Controls.description_empty
#print axioms JsProof.Test262.SymbolMethod.Controls.description_missing
#print axioms JsProof.Test262.SymbolMethod.Controls.description_reject
#print axioms JsProof.Test262.SymbolMethod.Controls.description_wrong
#print axioms JsProof.Test262.SymbolMethod.Controls.description_own
#print axioms JsProof.Test262.SymbolMethod.Controls.description_wrong_key
