import Test262StringContextReplace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringContextReplace.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringContextReplace.lexAll s | return false
  return (StringContextReplace.parse ts).isSome

theorem excluded_forward_overflow : admitted r#"var src='zz';var rx=/^([a-z])\2$/;var repl='[$1]';if(src.replace(rx,repl)!=='[z]'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = false := by kernel_rfl
theorem excluded_flags : admitted r#"var src='zz';var rx=/^([a-z])\1$/g;var repl='[$1]';if(src.replace(rx,repl)!=='[z]'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var src='zz';var rx=/^([a-z])\1$/;var src='[$1]';if(src.replace(rx,repl)!=='[z]'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = false := by kernel_rfl
theorem excluded_changed_method : admitted r#"var src='zy';var rx=/^(z)\1$/;var repl='$1';if(src.replaceAll(rx,repl)!=='zy'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = false := by kernel_rfl
theorem excluded_changed_template : admitted r#"var src='zy';var rx=/^(z)\1$/;var repl='$1';if(src.replace(rx,src)!=='zy'){throw new Test262Error('unexpected'+src.replace(rx,repl));}"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"var src='bbbbbb,bbbb';var rx=/^(b+)\1*,\1+$/;var repl='<$1>';if(src.replace(rx,repl)!=='<bb>'){throw new Test262Error('unexpected'+src.replace(rx,repl));}other();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringContextReplace.Boundary.excluded_forward_overflow
#print axioms JsProof.Test262.StringContextReplace.Boundary.excluded_flags
#print axioms JsProof.Test262.StringContextReplace.Boundary.excluded_alias
#print axioms JsProof.Test262.StringContextReplace.Boundary.excluded_changed_method
#print axioms JsProof.Test262.StringContextReplace.Boundary.excluded_changed_template
#print axioms JsProof.Test262.StringContextReplace.Boundary.excluded_suffix

end JsProof.Test262.StringContextReplace.Boundary
