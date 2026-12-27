import Test262SymbolAutoBox
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolAutoBox.Controls

private def checked (source : String) : Option (Bool × Bool) :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check false ss, check true ss)
    | none => none
  | .error _ => none

theorem sloppy_absent : checked r#"var sym=Symbol('u');sym.key='value';assert.sameValue(sym.key,undefined);"# = some (true,false) := by kernel_rfl

theorem sloppy_pair : checked r#"let src=Symbol();src['a'+'b']=5;assert.sameValue(src.ab,undefined);"# = some (true,false) := by kernel_rfl

theorem sloppy_number : checked r#"const x=Symbol();x[62]=0;assert.sameValue(x['62'],undefined);"# = some (true,false) := by kernel_rfl

theorem sloppy_zero : checked r#"var x=Symbol();assert.sameValue(x[-0]=-0,-0);assert.sameValue(x[0],undefined);"# = some (true,false) := by kernel_rfl

theorem sloppy_token : checked r#"var item=Symbol('a');item[Symbol.iterator]=null;assert.sameValue(item[Symbol.iterator],undefined);"# = some (true,false) := by kernel_rfl

theorem sloppy_changed : checked r#"var sym=Symbol();sym.a=1;assert.sameValue(sym.a,1);"# = some (false,false) := by kernel_rfl

theorem sloppy_wrong_sign : checked r#"var sym=Symbol();assert.sameValue(sym.b=0,-0);"# = some (false,false) := by kernel_rfl

end JsProof.Test262.SymbolAutoBox.Controls

#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_absent
#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_pair
#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_number
#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_zero
#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_token
#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_changed
#print axioms JsProof.Test262.SymbolAutoBox.Controls.sloppy_wrong_sign
