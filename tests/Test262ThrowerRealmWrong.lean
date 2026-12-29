import Test262ThrowerRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ThrowerRealm.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ThrowerRealm.lexAll s | none
  let c ← ThrowerRealm.parse ts
  return ThrowerRealm.check c

theorem wrong_realm : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.throws(TypeError,function(){h();});"# = some false := by kernel_rfl
theorem wrong_local : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(here,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = some false := by kernel_rfl
theorem guest_difference : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.notSameValue(g,h);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ThrowerRealm.Wrong.wrong_realm
#print axioms JsProof.Test262.ThrowerRealm.Wrong.wrong_local
#print axioms JsProof.Test262.ThrowerRealm.Wrong.guest_difference

end JsProof.Test262.ThrowerRealm.Wrong
