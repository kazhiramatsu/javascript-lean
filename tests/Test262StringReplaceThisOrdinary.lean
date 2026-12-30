import Test262StringReplaceThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceThis.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceThis.lexAll s | none
  let c ← StringReplaceThis.parse ts
  return StringReplaceThis.check c

theorem ordinary_receiver : checked r#"var saved = this; var answer = 'q'.replace(/q/, function() { if (this === saved) { return 'yes'; } else { return 'no'; } }); assert.sameValue(answer, 'yes');"# = some true := by kernel_rfl
theorem strict_receiver : checked r#"var saved = this; var answer = 'q'.replace(/q/, function() { "use strict"; if (this === saved) { return 'yes'; } else { return 'no'; } }); assert.sameValue(answer, 'no');"# = some true := by kernel_rfl
theorem require_undefined : checked r#"var origin = this; 'ww'.replace(/w/,function(){'use strict'; if (this === origin) { throw new Test262Error('global'); } if (this !== undefined) { throw new Test262Error('wrong' + ' self ' + this); } return 'E'; });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceThis.Ordinary.ordinary_receiver
#print axioms JsProof.Test262.StringReplaceThis.Ordinary.strict_receiver
#print axioms JsProof.Test262.StringReplaceThis.Ordinary.require_undefined

end JsProof.Test262.StringReplaceThis.Ordinary
