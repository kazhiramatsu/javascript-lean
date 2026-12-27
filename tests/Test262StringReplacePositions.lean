import Test262StringReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem positions_reassign : checked r#"let v='u';v='aba'.replace('a','x');assert.sameValue(v,'xba');v=v.replaceAll('x','y');assert.sameValue(v,'yba');"# = some true := by kernel_rfl

theorem positions_asi : checked r#"var v;v='zaz'.replaceAll('z','Z')
assert.sameValue(v,'ZaZ')
v=v.replace('a','A');assert.sameValue(v,'ZAZ')"# = some true := by kernel_rfl

theorem positions_nonoverlap : checked r#"var s='aaaaa'.replaceAll('aa','-');assert.sameValue(s,'--a');"# = some true := by kernel_rfl

theorem positions_units : checked r#"assert.sameValue('🍊'.replaceAll('','!'),'!\uD83C!\uDF4A!');"# = some true := by kernel_rfl

theorem positions_nohit : checked r#"assert.sameValue(''.replaceAll('abc','hi'),'');"# = some true := by kernel_rfl

theorem positions_final : checked r#"assert.sameValue(''.replaceAll('','hi'),'hi');"# = some true := by kernel_rfl

theorem positions_omitted : checked r#"assert.sameValue('xyx'.replace('x'),'undefinedyx');"# = some true := by kernel_rfl

theorem positions_big : checked r#"assert.sameValue('1x1'.replaceAll(1n,true),'truextrue');"# = some true := by kernel_rfl

theorem positions_first : checked r#"assert.sameValue('xxxx'.replace('xx','q'),'qq');"# = some false := by kernel_rfl

theorem positions_wronggap : checked r#"assert.sameValue('q'.replaceAll('','-'),'-q');"# = some false := by kernel_rfl

theorem positions_early : checked r#"var r='bc'.replace('b','t');assert.sameValue(r,'bc');r='jk'.replace('k','t');assert.sameValue(r,'jt');"# = some false := by kernel_rfl

end JsProof.Test262.StringReplace.Controls

#print axioms JsProof.Test262.StringReplace.Controls.positions_reassign
#print axioms JsProof.Test262.StringReplace.Controls.positions_asi
#print axioms JsProof.Test262.StringReplace.Controls.positions_nonoverlap
#print axioms JsProof.Test262.StringReplace.Controls.positions_units
#print axioms JsProof.Test262.StringReplace.Controls.positions_nohit
#print axioms JsProof.Test262.StringReplace.Controls.positions_final
#print axioms JsProof.Test262.StringReplace.Controls.positions_omitted
#print axioms JsProof.Test262.StringReplace.Controls.positions_big
#print axioms JsProof.Test262.StringReplace.Controls.positions_first
#print axioms JsProof.Test262.StringReplace.Controls.positions_wronggap
#print axioms JsProof.Test262.StringReplace.Controls.positions_early
