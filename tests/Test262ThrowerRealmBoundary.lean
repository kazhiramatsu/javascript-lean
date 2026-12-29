import Test262ThrowerRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ThrowerRealm.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ThrowerRealm.lexAll s | return false
  return (ThrowerRealm.parse ts).isSome

theorem excluded_sloppy : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = false := by kernel_rfl
theorem excluded_bad_portal : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new unbound.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = false := by kernel_rfl
theorem excluded_unknown_frame : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(unread,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var a=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = false := by kernel_rfl
theorem excluded_outer_return : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return
arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = false := by kernel_rfl
theorem excluded_bad_key : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"caller").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);"# = false := by kernel_rfl
theorem excluded_extra_creation : admitted r#"var peer=$262.createRealm().global;var here=function(){"use strict";return arguments;}();var a=(new peer.Function('"use strict";return arguments;'))();var b=(new peer.Function('"use strict"; return arguments;'))();var f=Object.getOwnPropertyDescriptor(here,"callee").set;var g=Object.getOwnPropertyDescriptor(a,"callee").get;var h=Object.getOwnPropertyDescriptor(b,"callee").set;assert.notSameValue(f,g);assert.sameValue(g,h);$262.createRealm();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_sloppy
#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_bad_portal
#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_unknown_frame
#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_shadow
#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_outer_return
#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_bad_key
#print axioms JsProof.Test262.ThrowerRealm.Boundary.excluded_extra_creation

end JsProof.Test262.ThrowerRealm.Boundary
