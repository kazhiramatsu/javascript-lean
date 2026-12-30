import Test262StringContextReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringContextReplace.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringContextReplace.lexAll s | none
  let c ← StringContextReplace.parse ts
  return StringContextReplace.check c

theorem backtracking : checked r#"var src='bbbbbb,bbbb';var rx=/^(b+)\1*,\1+$/;var repl='<$1>';if(src.replace(rx,repl)!=='<bb>'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = some true := by kernel_rfl
theorem same_class : checked r#"var src='zz';var rx=/^([a-z])\1$/;var repl='[$1]';if(src.replace(rx,repl)!=='[z]'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = some true := by kernel_rfl
theorem literal_miss : checked r#"var src='zy';var rx=/^(z)\1$/;var repl='$1';if(src.replace(rx,repl)!=='zy'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringContextReplace.Ordinary.backtracking
#print axioms JsProof.Test262.StringContextReplace.Ordinary.same_class
#print axioms JsProof.Test262.StringContextReplace.Ordinary.literal_miss

end JsProof.Test262.StringContextReplace.Ordinary
