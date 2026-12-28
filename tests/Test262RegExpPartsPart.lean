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

theorem part_optional : checked r#"var pieces=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');"# = some true := by kernel_rfl

theorem part_tail : checked r#"var pieces=/z/[Symbol.split]('xzyzz');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');assert.sameValue(pieces[2],'');assert.sameValue(pieces[3],'');"# = some true := by kernel_rfl

theorem part_space : checked r#"var sample={toString:function(){return 'x y';}};var pieces=/ /[Symbol.split](sample);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');"# = some true := by kernel_rfl

theorem part_empty : checked r#"var pieces=/(?:)/[Symbol.split]('mq');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'q');"# = some true := by kernel_rfl

theorem part_source : checked r#"var pieces=/z/[Symbol.split]('');assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'');"# = some true := by kernel_rfl

theorem part_nothing : checked r#"var pieces=/(?:)/[Symbol.split]('');assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);"# = some true := by kernel_rfl

theorem part_sticky : checked r#"var pieces=/Z/iy[Symbol.split]('xzqw');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'qw');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpParts.Controls

#print axioms JsProof.Test262.RegExpParts.Controls.part_optional
#print axioms JsProof.Test262.RegExpParts.Controls.part_tail
#print axioms JsProof.Test262.RegExpParts.Controls.part_space
#print axioms JsProof.Test262.RegExpParts.Controls.part_empty
#print axioms JsProof.Test262.RegExpParts.Controls.part_source
#print axioms JsProof.Test262.RegExpParts.Controls.part_nothing
#print axioms JsProof.Test262.RegExpParts.Controls.part_sticky
