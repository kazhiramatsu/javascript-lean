import Test262SymbolInstance
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolInstance.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem probe_plain : checked r#"var q=Symbol();var obj=Object(Symbol('q'));assert.throws(TypeError,function(){q();});"# = some true := by kernel_rfl

theorem probe_wrapper : checked r#"let s=Symbol('a');const t=Object(Symbol('a'));assert.throws(TypeError,function(){new t();});"# = some true := by kernel_rfl

theorem probe_repeat : checked r#"var a=Symbol();var b=Object(Symbol());assert.throws(TypeError,function(){b();});assert.throws(TypeError,function(){new a();});"# = some true := by kernel_rfl

theorem probe_range : checked r#"var a=Symbol();var b=Object(Symbol());assert.throws(RangeError,function(){a();});"# = some false := by kernel_rfl

theorem probe_reference : checked r#"var a=Symbol();var b=Object(Symbol());assert.throws(ReferenceError,function(){new b();});"# = some false := by kernel_rfl

end JsProof.Test262.SymbolInstance.Controls

#print axioms JsProof.Test262.SymbolInstance.Controls.probe_plain
#print axioms JsProof.Test262.SymbolInstance.Controls.probe_wrapper
#print axioms JsProof.Test262.SymbolInstance.Controls.probe_repeat
#print axioms JsProof.Test262.SymbolInstance.Controls.probe_range
#print axioms JsProof.Test262.SymbolInstance.Controls.probe_reference
