import Test262RegExpCompare
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompare.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem agree_direct : checked r#"var e=/ab/;assert.sameValue(e.test('abc'),e.exec('ab')!==null);"# = some true := by kernel_rfl

theorem agree_stored : checked r#"var data=new Number(1.25);var e=/25|52/;assert.sameValue(e.test(data),e.exec(data)!==null,'read twice');"# = some true := by kernel_rfl

theorem agree_functions : checked r#"var e=/^a*$/;assert.sameValue(e.test((function(){return 'aaa';})()),e.exec('a')!==null);"# = some true := by kernel_rfl

theorem agree_declaration : checked r#"var e=/ef/;assert.sameValue(e.test(y),e.exec(y)!==null);var y;"# = some true := by kernel_rfl

theorem agree_omitted : checked r#"var e=/^un/;assert.sameValue(e.test(),e.exec(undefined)!==null);"# = some true := by kernel_rfl

theorem agree_captured : checked r#"var input=new String('zabbbab');var e=/(z)((a+)?(b+)?)*$/;assert.sameValue(e.test(input),e.exec(input)!==null);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompare.Controls

#print axioms JsProof.Test262.RegExpCompare.Controls.agree_direct
#print axioms JsProof.Test262.RegExpCompare.Controls.agree_stored
#print axioms JsProof.Test262.RegExpCompare.Controls.agree_functions
#print axioms JsProof.Test262.RegExpCompare.Controls.agree_declaration
#print axioms JsProof.Test262.RegExpCompare.Controls.agree_omitted
#print axioms JsProof.Test262.RegExpCompare.Controls.agree_captured
