import Test262RegExpParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_first : checked r#"var pieces=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'mp');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');"# = some false := by kernel_rfl

theorem bad_empty : checked r#"var pieces=/z/[Symbol.split]('');assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);"# = some false := by kernel_rfl

theorem bad_optional : checked r#"var pieces=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],'');assert.sameValue(pieces[3],'nr');"# = some false := by kernel_rfl

theorem bad_group : checked r#"var pieces=/(.)/[Symbol.split]('mn',2);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'n');"# = some false := by kernel_rfl

theorem bad_error : checked r#"var obj={valueOf:function(){throw new Test262Error();}};assert.throws(TypeError,function(){/./[Symbol.split]('abc',obj);});"# = some false := by kernel_rfl

theorem bad_end : checked r#"var pieces=/z/[Symbol.split]('xzyzz');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert.sameValue(pieces[2],'');assert.sameValue(pieces[3],'');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpParts.Controls

#print axioms JsProof.Test262.RegExpParts.Controls.bad_first
#print axioms JsProof.Test262.RegExpParts.Controls.bad_empty
#print axioms JsProof.Test262.RegExpParts.Controls.bad_optional
#print axioms JsProof.Test262.RegExpParts.Controls.bad_group
#print axioms JsProof.Test262.RegExpParts.Controls.bad_error
#print axioms JsProof.Test262.RegExpParts.Controls.bad_end
