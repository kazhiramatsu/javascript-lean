import Test262ThrowerRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ThrowerRealm.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ThrowerRealm.lexAll s | none
  let c ← ThrowerRealm.parse ts
  return ThrowerRealm.check c

theorem separate_frames : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = some true := by kernel_rfl
theorem foreign_throw : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.throws(peer.TypeError,function(){h();});"# = some true := by kernel_rfl
theorem read_twice : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(a,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = some true := by kernel_rfl
theorem same_realm_errors : checked r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.throws(TypeError,function(){f();});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ThrowerRealm.Ordinary.separate_frames
#print axioms JsProof.Test262.ThrowerRealm.Ordinary.foreign_throw
#print axioms JsProof.Test262.ThrowerRealm.Ordinary.read_twice
#print axioms JsProof.Test262.ThrowerRealm.Ordinary.same_realm_errors

end JsProof.Test262.ThrowerRealm.Ordinary
