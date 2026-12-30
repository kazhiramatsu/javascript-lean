import Test262Directive
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.Directive.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function foo(){'anything' /*\n*/\"use strict\"\nreturn (this === undefined);} assert(foo.call(undefined));" = some true := by kernel_rfl
example : inspect "function testcase(){var interface=3;'use strict';var public=7;assert.sameValue(public,7);assert.sameValue(interface,3);}testcase();" = some true := by kernel_rfl
example : inspect "function foo(){\"use\\x20strict\";return (this === undefined);} assert(foo.call(undefined));" = some false := by kernel_rfl
example : inspect "function foo(){'use\\u0020strict';return (this !== undefined);} assert(foo.call(undefined));" = some true := by kernel_rfl
example : inspect "function foo(){'use str\\\nict';return (this === undefined);} assert(foo.call(undefined));" = some false := by kernel_rfl
example : inspect "function foo(){'use str\\\nict';return (this !== undefined);} assert(foo.call(undefined));" = some true := by kernel_rfl
example : inspect "function foo(){\"use strict\";;return (this === undefined);} assert(foo.call(undefined));" = some true := by kernel_rfl
example : inspect "function foo(){;\"use strict\";return (this === undefined);} assert(foo.call(undefined));" = some false := by kernel_rfl
example : inspect "function foo(){var x;\"use strict\";return (this !== undefined);} assert(foo.call(undefined));" = some true := by kernel_rfl
example : inspect "function foo(){'use strict'/*no*/return (this === undefined);} assert(foo.call(undefined));" = none := by kernel_rfl
example : inspect "function foo(){\"use strict\"\nreturn\n(this === undefined);} assert(foo.call(undefined));" = none := by kernel_rfl
example : inspect "function foo(){\"use strict\"\n(1);return (this === undefined);} assert(foo.call(undefined));" = none := by kernel_rfl
example : inspect "function foo(){\"use strict\"\n+\"ok\";return (this === undefined);} assert(foo.call(undefined));" = none := by kernel_rfl
example : inspect "function testcase(){'use strict';var public=7;assert.sameValue(public,7);}testcase();" = some false := by kernel_rfl
example : inspect "function testcase(){\"USE STRICT\";var public=7;assert.sameValue(public,7);}testcase();" = some true := by kernel_rfl
example : inspect "function testcase(){var public=7;'use strict';assert.sameValue(public,7);}testcase();" = some true := by kernel_rfl
example : inspect "function testcase(){var public=7;assert.sameValue(public,7);'use strict';}testcase();" = some true := by kernel_rfl
example : inspect "function testcase(){var interface=3;'use strict';var public=7;assert.sameValue(public,7);assert.sameValue(interface,4);}testcase();" = some false := by kernel_rfl
example : inspect "function testcase(){var interface=3;'use strict';var public=7;assert.sameValue(public,7);assert.sameValue(interface,3);}testcase();y=2;" = none := by kernel_rfl

end JsProof.Test262.Directive.Tests

#print axioms JsProof.Test262.Directive.Item
#print axioms JsProof.Test262.Directive.Body
#print axioms JsProof.Test262.Directive.localMode
#print axioms JsProof.Test262.Directive.effective
#print axioms JsProof.Test262.Directive.inherited
#print axioms JsProof.Test262.Directive.ignores_suffix
#print axioms JsProof.Test262.Directive.no_escape
#print axioms JsProof.Test262.Directive.exact_directive
#print axioms JsProof.Test262.Directive.Active
#print axioms JsProof.Test262.Directive.active_iff
#print axioms JsProof.Test262.Directive.strict_iff
#print axioms JsProof.Test262.Directive.startsItem
#print axioms JsProof.Test262.Directive.endLiteral
#print axioms JsProof.Test262.Directive.literals
#print axioms JsProof.Test262.Directive.isString
#print axioms JsProof.Test262.Directive.Prefix
#print axioms JsProof.Test262.Directive.complete_prefix
#print axioms JsProof.Test262.Directive.Prefix.exhausted
#print axioms JsProof.Test262.Directive.leading
#print axioms JsProof.Test262.Directive.continuation
#print axioms JsProof.Test262.Directive.textMessage
#print axioms JsProof.Test262.Directive.assigned
#print axioms JsProof.Test262.Directive.binds
#print axioms JsProof.Test262.Directive.returns
#print axioms JsProof.Test262.Directive.control
#print axioms JsProof.Test262.Directive.role
#print axioms JsProof.Test262.Directive.public_name
#print axioms JsProof.Test262.Directive.interface_name
#print axioms JsProof.Test262.Directive.key
#print axioms JsProof.Test262.Directive.number
#print axioms JsProof.Test262.Directive.fresh
#print axioms JsProof.Test262.Directive.enter
#print axioms JsProof.Test262.Directive.slot
#print axioms JsProof.Test262.Directive.Program
#print axioms JsProof.Test262.Directive.approved
#print axioms JsProof.Test262.Directive.Observed
#print axioms JsProof.Test262.Directive.approved_iff
#print axioms JsProof.Test262.Directive.lex
#print axioms JsProof.Test262.Directive.declaration
#print axioms JsProof.Test262.Directive.compareToken
#print axioms JsProof.Test262.Directive.afterBarrier
#print axioms JsProof.Test262.Directive.receiver
#print axioms JsProof.Test262.Directive.assignment
#print axioms JsProof.Test262.Directive.variableStatement
#print axioms JsProof.Test262.Directive.assertValue
#print axioms JsProof.Test262.Directive.checkedNumber
#print axioms JsProof.Test262.Directive.bindings
#print axioms JsProof.Test262.Directive.parse
#print axioms JsProof.Test262.Directive.Pass
#print axioms JsProof.Test262.Directive.verified
#print axioms JsProof.Test262.Directive.Pass.replay
#print axioms JsProof.Test262.Directive.no_injected_directive
