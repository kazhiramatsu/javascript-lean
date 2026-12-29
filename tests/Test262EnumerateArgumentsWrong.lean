import Test262EnumerateArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateArguments.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateArguments.lexAll s | none
  let c ← EnumerateArguments.parse ts
  return EnumerateArguments.check c

theorem formals : checked r#"function audit(k,l){var names=Object.keys(arguments);if(names.length===2&&names[0] in arguments)return true;}assert(audit(44));"# = some false := by kernel_rfl
theorem past_end : checked r#"function gather(){var list=Object.keys(arguments);if(list.length===2&&list[2] in arguments)return true;}assert(gather(false,'ok'));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateArguments.Wrong.formals
#print axioms JsProof.Test262.EnumerateArguments.Wrong.past_end

end JsProof.Test262.EnumerateArguments.Wrong
