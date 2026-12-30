import Test262StringContextReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringContextReplace.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringContextReplace.lexAll s | none
  let c ← StringContextReplace.parse ts
  return StringContextReplace.check c

theorem first_guess : checked r#"var src='bbbbbb,bbbb';var rx=/^(b+)\1*,\1+$/;var repl='<$1>';if(src.replace(rx,repl)!=='<bbbbbb>'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = some false := by kernel_rfl
theorem whole_match : checked r#"var src='zz';var rx=/^([a-z])\1$/;var repl='[$1]';if(src.replace(rx,repl)!=='[zz]'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = some false := by kernel_rfl
theorem missing_match : checked r#"var src='zy';var rx=/^(z)\1$/;var repl='$1';if(src.replace(rx,repl)!=='z'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringContextReplace.Wrong.first_guess
#print axioms JsProof.Test262.StringContextReplace.Wrong.whole_match
#print axioms JsProof.Test262.StringContextReplace.Wrong.missing_match

end JsProof.Test262.StringContextReplace.Wrong
