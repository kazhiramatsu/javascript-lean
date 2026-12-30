import Test262StringReplaceThis
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceThis.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringReplaceThis.lexAll s | return false
  return (StringReplaceThis.parse ts).isSome

theorem excluded_escape : admitted r#"var origin = this; 'ww'.replace(/w/,function(){'use\x20strict'; if (this === origin) { throw new Test262Error('global'); } if (this !== undefined) { throw new Test262Error('wrong' + ' self ' + this); } return 'E'; });"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var saved = this; var answer = 'q'.replace(/q/, function(saved) { if (this === saved) { return 'yes'; } else { return 'no'; } }); assert.sameValue(answer, 'yes');"# = false := by kernel_rfl
theorem excluded_break_return : admitted r#"var saved = this; var answer = 'q'.replace(/q/, function() { "use strict"; if (this === saved) { return
'yes'; } else { return 'no'; } }); assert.sameValue(answer, 'yes');"# = false := by kernel_rfl
theorem excluded_other_ref : admitted r#"var saved = this; var answer = 'q'.replace(/q/, function() { if (this === answer) { return 'yes'; } else { return 'no'; } }); assert.sameValue(answer, 'yes');"# = false := by kernel_rfl
theorem excluded_wrong_result : admitted r#"var saved = this; var answer = 'q'.replace(/q/, function() { "use strict"; if (this === saved) { return 'yes'; } else { return 'no'; } }); assert.sameValue(saved, 'yes');"# = false := by kernel_rfl
theorem excluded_break_throw : admitted r#"var origin = this; 'ww'.replace(/w/,function(){'use strict'; if (this === origin) { throw
new Test262Error('global'); } if (this !== undefined) { throw new Test262Error('wrong' + ' self ' + this); } return 'E'; });"# = false := by kernel_rfl
theorem excluded_trail : admitted r#"var saved = this; var answer = 'q'.replace(/q/, function() { if (this === saved) { return 'yes'; } else { return 'no'; } }); assert.sameValue(answer, 'yes'); probe();"# = false := by kernel_rfl
theorem excluded_expression : admitted r#"var origin = this; 'ww'.replace(/w/,function(){'use strict'; if (this === origin) { throw new Test262Error('global'); } if (this != undefined) { throw new Test262Error('wrong' + ' self ' + this); } return 'E'; });"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_escape
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_break_return
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_other_ref
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_wrong_result
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_break_throw
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_trail
#print axioms JsProof.Test262.StringReplaceThis.Boundary.excluded_expression

end JsProof.Test262.StringReplaceThis.Boundary
