import Test262SmInnerCaller
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmInnerCaller.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (expected .standard false).notices = [0,1] := by kernel_rfl
example : (expected .conceal true).notices = [0,1] := by kernel_rfl
example : (expected .conceal false).notices = [] := by kernel_rfl
example : (expected .reveal false).notices = [0] := by kernel_rfl
example : (expected .reveal true).attempts = [] := by kernel_rfl
example : (expected .reveal false).attempts = [(.object 8,false),(.primitive .null,true)] := by kernel_rfl
example : (expected .reveal false).tasks.lookup 0 = some (.settled (.rejected (.testError 11))) := by kernel_rfl
example : (expected .reveal false).tasks.lookup 1 = some (.settled (.fulfilled (.scalar .undef))) := by kernel_rfl
example : (expected .conceal true).tasks.lookup 0 = some (.settled (.rejected (.object 11))) := by kernel_rfl
example : (expected .conceal true).tasks.lookup 1 = some (.settled (.rejected (.object 12))) := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = some true := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){\"use strict\";\nvar inner=g();assert.sameValue(inner,null)})()" = some true := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){\nvar inner=g();assert.sameValue(inner,null)})()" = some false := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){'use strict';var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = some false := by kernel_rfl
example : inspect "function g(){return/*\n*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = none := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async\nfunction f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = none := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use\\x20strict'\nvar inner=g();assert.sameValue(inner,null)})()" = none := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})()\n(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = none := by kernel_rfl
example : inspect "function g(){return/*x*/f.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = none := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,undefined)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})()" = none := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})();" = some true := by kernel_rfl
example : inspect "function g(){return/*x*/g.caller}\n(async function f(){var inner=g()\nassert.sameValue(inner,null)})();(async function f(){'use strict'\nvar inner=g();assert.sameValue(inner,null)})();x()" = none := by kernel_rfl

end JsProof.Test262.SmInnerCaller.Tests

#print axioms JsProof.Test262.SmInnerCaller.lex
#print axioms JsProof.Test262.SmInnerCaller.Program
#print axioms JsProof.Test262.SmInnerCaller.invocation
#print axioms JsProof.Test262.SmInnerCaller.parse
#print axioms JsProof.Test262.SmInnerCaller.Host
#print axioms JsProof.Test262.SmInnerCaller.Host.policy
#print axioms JsProof.Test262.SmInnerCaller.Host.frames
#print axioms JsProof.Test262.SmInnerCaller.kind
#print axioms JsProof.Test262.SmInnerCaller.query
#print axioms JsProof.Test262.SmInnerCaller.disclosure
#print axioms JsProof.Test262.SmInnerCaller.no_strict
#print axioms JsProof.Test262.SmInnerCaller.strict_reader
#print axioms JsProof.Test262.SmInnerCaller.throws_iff
#print axioms JsProof.Test262.SmInnerCaller.heap
#print axioms JsProof.Test262.SmInnerCaller.search
#print axioms JsProof.Test262.SmInnerCaller.distinct
#print axioms JsProof.Test262.SmInnerCaller.result
#print axioms JsProof.Test262.SmInnerCaller.getter
#print axioms JsProof.Test262.SmInnerCaller.Access
#print axioms JsProof.Test262.SmInnerCaller.accessed
#print axioms JsProof.Test262.SmInnerCaller.shared
#print axioms JsProof.Test262.SmInnerCaller.recorded
#print axioms JsProof.Test262.SmInnerCaller.Tasks
#print axioms JsProof.Test262.SmInnerCaller.Exit
#print axioms JsProof.Test262.SmInnerCaller.check
#print axioms JsProof.Test262.SmInnerCaller.exitOf
#print axioms JsProof.Test262.SmInnerCaller.trace
#print axioms JsProof.Test262.SmInnerCaller.outcomes
#print axioms JsProof.Test262.SmInnerCaller.Exit.answer
#print axioms JsProof.Test262.SmInnerCaller.Exit.tracked
#print axioms JsProof.Test262.SmInnerCaller.supported
#print axioms JsProof.Test262.SmInnerCaller.updated
#print axioms JsProof.Test262.SmInnerCaller.Settlement
#print axioms JsProof.Test262.SmInnerCaller.settlement
#print axioms JsProof.Test262.SmInnerCaller.once
#print axioms JsProof.Test262.SmInnerCaller.final
#print axioms JsProof.Test262.SmInnerCaller.Both
#print axioms JsProof.Test262.SmInnerCaller.both
#print axioms JsProof.Test262.SmInnerCaller.Record
#print axioms JsProof.Test262.SmInnerCaller.inspect
#print axioms JsProof.Test262.SmInnerCaller.expected
#print axioms JsProof.Test262.SmInnerCaller.canonical
#print axioms JsProof.Test262.SmInnerCaller.classification
#print axioms JsProof.Test262.SmInnerCaller.Record.tasks
#print axioms JsProof.Test262.SmInnerCaller.Record.notices
#print axioms JsProof.Test262.SmInnerCaller.notices
#print axioms JsProof.Test262.SmInnerCaller.tracker
#print axioms JsProof.Test262.SmInnerCaller.start
#print axioms JsProof.Test262.SmInnerCaller.run
#print axioms JsProof.Test262.SmInnerCaller.returns
#print axioms JsProof.Test262.SmInnerCaller.Behavior
#print axioms JsProof.Test262.SmInnerCaller.behavior
#print axioms JsProof.Test262.SmInnerCaller.Runs
#print axioms JsProof.Test262.SmInnerCaller.approved
#print axioms JsProof.Test262.SmInnerCaller.approved_iff
#print axioms JsProof.Test262.SmInnerCaller.Pass
#print axioms JsProof.Test262.SmInnerCaller.verified
#print axioms JsProof.Test262.SmInnerCaller.Pass.replay
#print axioms JsProof.Test262.SmInnerCaller.Pass.outcomes
#print axioms JsProof.Test262.SmInnerCaller.accepted_only
