import Test262CallerPolicy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallerPolicy.Tests

open JsProof.Values


def inspect (mode : Mode) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example (v : Via) : Execution .active (.wrapper v) (.script (.normal (if v.returned then .object 8 else .primitive .undef))) := active_result _
example (v : Via) : Execution .thrower (.wrapper v) (.script .typeError) := standard_result _
example (direct : Bool) : Execution .active (.evaluate direct) (.script (.normal (.primitive .null))) := active_result _
example : Conceals .opaque ∧ finishScript .opaque (.active .variable true) = .assertionFailed :=
  opaque_fails rfl rfl
example : (read .active (.pair .variable .immediate true) []).2.length = 2 := by kernel_rfl
example : (read .thrower (.pair .variable .immediate true) []).2.length = 1 := by kernel_rfl
example : (read .active (.alternate .getter) []).2.length = 1 := by kernel_rfl
example : (read .active (.alternate .bound) []).2.length = 2 := by kernel_rfl
example : inspect .strict "function fn(){}assert.throws(TypeError,function(){fn.caller;});" = some true := by kernel_rfl
example : inspect .strict "function fn(){}assert.throws(TypeError,function(){fn.arguments;});" = none := by kernel_rfl
example : inspect .direct "assert.throws(TypeError,function(){var obj=new(function(){'use strict';gNonStrict();});});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "var f=function(){'use strict';gNonStrict();}\nassert.throws(TypeError,function(){f();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "var f=function(){'use strict';gNonStrict();}assert.throws(TypeError,function(){f();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = none := by kernel_rfl
example : inspect .direct "assert.throws(TypeError,function(){(function(){function f(){'use strict';gNonStrict();}return f();})();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "assert.throws(TypeError,function(){(function(){function f(){'use strict';gNonStrict();}return\nf();})();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = none := by kernel_rfl
example : inspect .generated "var f=new Function(\"'use strict';gNonStrict();\");assert.throws(TypeError,function(){f();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "var f=Function(\"'use strict';gNonStrict();\");assert.throws(TypeError,function(){f();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some false := by kernel_rfl
example : inspect .generated "var f=Function(\"'use\\\\x20strict';gNonStrict();\");assert.throws(TypeError,function(){f();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some false := by kernel_rfl
example : inspect .generated "var f=Function(\"'use strict';gNonStrict();f();\");assert.throws(TypeError,function(){f();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some false := by kernel_rfl
example : inspect .legacyGenerated "eval(\"'use strict';gNonStrict();\");function gNonStrict(){return gNonStrict.caller;}" = some true := by kernel_rfl
example : inspect .legacyGenerated "var my_eval=eval;my_eval(\"'use strict';gNonStrict();\");function gNonStrict(){return gNonStrict.caller;}" = some true := by kernel_rfl
example : inspect .direct "var o={};Object.defineProperty(o,'foo',{set:function(stuff){'use strict';gNonStrict();}});assert.throws(TypeError,function(){o.foo=23;});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "var o={get foo(){'use strict';gNonStrict();}}\nassert.throws(TypeError,function(){o.foo;});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "function f(){'use strict';gNonStrict();};var o={};assert.throws(TypeError,function(){f.bind(o)();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = some true := by kernel_rfl
example : inspect .direct "function f(){'use strict';gNonStrict();};assert.throws(TypeError,function(){f.bind(o)();});function gNonStrict(){return gNonStrict.caller||gNonStrict.caller.throwTypeError;}" = none := by kernel_rfl
example : inspect .legacy "function f(){return gNonStrict();};(function(){'use strict';f.apply(null);})();function gNonStrict(){return gNonStrict.caller;}" = some true := by kernel_rfl
example : inspect .legacyGenerated "function f(){return gNonStrict();};(function(){'use strict';return new Function('return f();')();})();function gNonStrict(){return gNonStrict.caller;}" = some true := by kernel_rfl
example : inspect .legacyGenerated "function f(){return gNonStrict();};(function(){'use strict';return\nnew Function('return f();')();})();function gNonStrict(){return gNonStrict.caller;}" = none := by kernel_rfl
example : inspect .legacyGenerated "function f(){return gNonStrict();};(function(){'use strict';return eval('f();');})();function gNonStrict(){return gNonStrict.caller;}" = some true := by kernel_rfl
example : inspect .generated "function f(){return gNonStrict();};(function(){'use strict';return eval('f();');})();function gNonStrict(){return gNonStrict.caller;}" = some false := by kernel_rfl
example : inspect .generated "var gNonStrict=Function('return gNonStrict.caller||gNonStrict.caller.throwTypeError;');function f(){'use strict';gNonStrict();}assert.throws(TypeError,function(){f();});" = some true := by kernel_rfl
example : inspect .direct "var o={get gNonStrict(){var tmp=Object.getOwnPropertyDescriptor(o,\"gNonStrict\").get;return tmp.caller||tmp.caller.throwTypeError;}};function f(){'use strict';return o.gNonStrict;}assert.throws(TypeError,function(){f();});" = some true := by kernel_rfl
example : inspect .direct "assert.throws(TypeError,function(){(function(){'use strict';gNonStrict();})();});function gNonStrict(){return gNonStrict.caller&&gNonStrict.caller.throwTypeError;}" = none := by kernel_rfl

end JsProof.Test262.CallerPolicy.Tests

#print axioms JsProof.Test262.CallerPolicy.directive
#print axioms JsProof.Test262.CallerPolicy.either
#print axioms JsProof.Test262.CallerPolicy.part
#print axioms JsProof.Test262.CallerPolicy.raw
#print axioms JsProof.Test262.CallerPolicy.scan
#print axioms JsProof.Test262.CallerPolicy.Scanned
#print axioms JsProof.Test262.CallerPolicy.sound
#print axioms JsProof.Test262.CallerPolicy.Scanned.unique
#print axioms JsProof.Test262.CallerPolicy.tokenize
#print axioms JsProof.Test262.CallerPolicy.lex
#print axioms JsProof.Test262.CallerPolicy.scanned
#print axioms JsProof.Test262.CallerPolicy.decoded
#print axioms JsProof.Test262.CallerPolicy.nested
#print axioms JsProof.Test262.CallerPolicy.Mode
#print axioms JsProof.Test262.CallerPolicy.Mode.strictScript
#print axioms JsProof.Test262.CallerPolicy.Mode.needsExtension
#print axioms JsProof.Test262.CallerPolicy.Head
#print axioms JsProof.Test262.CallerPolicy.Way
#print axioms JsProof.Test262.CallerPolicy.Arg
#print axioms JsProof.Test262.CallerPolicy.Via
#print axioms JsProof.Test262.CallerPolicy.Helper
#print axioms JsProof.Test262.CallerPolicy.Code
#print axioms JsProof.Test262.CallerPolicy.Form
#print axioms JsProof.Test262.CallerPolicy.Via.code
#print axioms JsProof.Test262.CallerPolicy.Form.code
#print axioms JsProof.Test262.CallerPolicy.Form.legacy
#print axioms JsProof.Test262.CallerPolicy.Form.mode
#print axioms JsProof.Test262.CallerPolicy.SourceKind
#print axioms JsProof.Test262.CallerPolicy.Via.kind
#print axioms JsProof.Test262.CallerPolicy.Form.kind
#print axioms JsProof.Test262.CallerPolicy.Program
#print axioms JsProof.Test262.CallerPolicy.through
#print axioms JsProof.Test262.CallerPolicy.directiveBody
#print axioms JsProof.Test262.CallerPolicy.localStrict
#print axioms JsProof.Test262.CallerPolicy.inherited_mode
#print axioms JsProof.Test262.CallerPolicy.SourceKind.context
#print axioms JsProof.Test262.CallerPolicy.Code.strict
#print axioms JsProof.Test262.CallerPolicy.SourceKind.strict
#print axioms JsProof.Test262.CallerPolicy.function_mode
#print axioms JsProof.Test262.CallerPolicy.eval_modes
#print axioms JsProof.Test262.CallerPolicy.indirect_mode
#print axioms JsProof.Test262.CallerPolicy.Reader
#print axioms JsProof.Test262.CallerPolicy.guardBody
#print axioms JsProof.Test262.CallerPolicy.call
#print axioms JsProof.Test262.CallerPolicy.contents
#print axioms JsProof.Test262.CallerPolicy.decode
#print axioms JsProof.Test262.CallerPolicy.identity
#print axioms JsProof.Test262.CallerPolicy.Prepared
#print axioms JsProof.Test262.CallerPolicy.prepared
#print axioms JsProof.Test262.CallerPolicy.Interior
#print axioms JsProof.Test262.CallerPolicy.interior
#print axioms JsProof.Test262.CallerPolicy.Interior.unique
#print axioms JsProof.Test262.CallerPolicy.accepts
#print axioms JsProof.Test262.CallerPolicy.Embedded
#print axioms JsProof.Test262.CallerPolicy.embedded
#print axioms JsProof.Test262.CallerPolicy.Program.compiles
#print axioms JsProof.Test262.CallerPolicy.beginThrow
#print axioms JsProof.Test262.CallerPolicy.endThrow
#print axioms JsProof.Test262.CallerPolicy.strictStart
#print axioms JsProof.Test262.CallerPolicy.strictG
#print axioms JsProof.Test262.CallerPolicy.closure
#print axioms JsProof.Test262.CallerPolicy.box
#print axioms JsProof.Test262.CallerPolicy.ret
#print axioms JsProof.Test262.CallerPolicy.finalG
#print axioms JsProof.Test262.CallerPolicy.inactive
#print axioms JsProof.Test262.CallerPolicy.named
#print axioms JsProof.Test262.CallerPolicy.closed
#print axioms JsProof.Test262.CallerPolicy.owner
#print axioms JsProof.Test262.CallerPolicy.invokeOuter
#print axioms JsProof.Test262.CallerPolicy.oneOwner
#print axioms JsProof.Test262.CallerPolicy.insideOwner
#print axioms JsProof.Test262.CallerPolicy.twoOwners
#print axioms JsProof.Test262.CallerPolicy.dynamicCall
#print axioms JsProof.Test262.CallerPolicy.constructed
#print axioms JsProof.Test262.CallerPolicy.evaluated
#print axioms JsProof.Test262.CallerPolicy.access
#print axioms JsProof.Test262.CallerPolicy.operation
#print axioms JsProof.Test262.CallerPolicy.argument
#print axioms JsProof.Test262.CallerPolicy.Via.returned
#print axioms JsProof.Test262.CallerPolicy.Via.needsGlobal
#print axioms JsProof.Test262.CallerPolicy.Via.needsBox
#print axioms JsProof.Test262.CallerPolicy.callBridge
#print axioms JsProof.Test262.CallerPolicy.forwarding
#print axioms JsProof.Test262.CallerPolicy.routed
#print axioms JsProof.Test262.CallerPolicy.alternateG
#print axioms JsProof.Test262.CallerPolicy.alternate
#print axioms JsProof.Test262.CallerPolicy.parse
#print axioms JsProof.Test262.CallerPolicy.Arg.raw
#print axioms JsProof.Test262.CallerPolicy.Arg.bound
#print axioms JsProof.Test262.CallerPolicy.this_argument
#print axioms JsProof.Test262.CallerPolicy.forward
#print axioms JsProof.Test262.CallerPolicy.transparent
#print axioms JsProof.Test262.CallerPolicy.Via.actual
#print axioms JsProof.Test262.CallerPolicy.Via.enter
#print axioms JsProof.Test262.CallerPolicy.entered
#print axioms JsProof.Test262.CallerPolicy.Routed
#print axioms JsProof.Test262.CallerPolicy.routing
#print axioms JsProof.Test262.CallerPolicy.opOf
#print axioms JsProof.Test262.CallerPolicy.transfer
#print axioms JsProof.Test262.CallerPolicy.transferred
#print axioms JsProof.Test262.CallerPolicy.Site
#print axioms JsProof.Test262.CallerPolicy.Frame
#print axioms JsProof.Test262.CallerPolicy.Stack
#print axioms JsProof.Test262.CallerPolicy.Via.frames
#print axioms JsProof.Test262.CallerPolicy.ordinary
#print axioms JsProof.Test262.CallerPolicy.topCall
#print axioms JsProof.Test262.CallerPolicy.Form.frames
#print axioms JsProof.Test262.CallerPolicy.Form.callContext
#print axioms JsProof.Test262.CallerPolicy.eval_top
#print axioms JsProof.Test262.CallerPolicy.nested_strict
#print axioms JsProof.Test262.CallerPolicy.caller_not_transitive
#print axioms JsProof.Test262.CallerPolicy.Kind
#print axioms JsProof.Test262.CallerPolicy.Form.leaf
#print axioms JsProof.Test262.CallerPolicy.Form.name
#print axioms JsProof.Test262.CallerPolicy.Form.guardOr
#print axioms JsProof.Test262.CallerPolicy.guarded_context
#print axioms JsProof.Test262.CallerPolicy.visible
#print axioms JsProof.Test262.CallerPolicy.visible_iff
#print axioms JsProof.Test262.CallerPolicy.guard_hidden
#print axioms JsProof.Test262.CallerPolicy.Policy
#print axioms JsProof.Test262.CallerPolicy.Policy.layout
#print axioms JsProof.Test262.CallerPolicy.Answer
#print axioms JsProof.Test262.CallerPolicy.Policy.query
#print axioms JsProof.Test262.CallerPolicy.Answer.completion
#print axioms JsProof.Test262.CallerPolicy.Policy.answer
#print axioms JsProof.Test262.CallerPolicy.parent_iff
#print axioms JsProof.Test262.CallerPolicy.Conceals
#print axioms JsProof.Test262.CallerPolicy.strict_hidden
#print axioms JsProof.Test262.CallerPolicy.active_parent
#print axioms JsProof.Test262.CallerPolicy.getter_blocked
#print axioms JsProof.Test262.CallerPolicy.child
#print axioms JsProof.Test262.CallerPolicy.no_own
#print axioms JsProof.Test262.CallerPolicy.memory
#print axioms JsProof.Test262.CallerPolicy.Policy.tick
#print axioms JsProof.Test262.CallerPolicy.getter
#print axioms JsProof.Test262.CallerPolicy.lookup
#print axioms JsProof.Test262.CallerPolicy.Access
#print axioms JsProof.Test262.CallerPolicy.access_step
#print axioms JsProof.Test262.CallerPolicy.standard_step
#print axioms JsProof.Test262.CallerPolicy.unchanged
#print axioms JsProof.Test262.CallerPolicy.NullRead
#print axioms JsProof.Test262.CallerPolicy.null_base
#print axioms JsProof.Test262.CallerPolicy.Inspect
#print axioms JsProof.Test262.CallerPolicy.Reads
#print axioms JsProof.Test262.CallerPolicy.read
#print axioms JsProof.Test262.CallerPolicy.observed
#print axioms JsProof.Test262.CallerPolicy.End
#print axioms JsProof.Test262.CallerPolicy.discard
#print axioms JsProof.Test262.CallerPolicy.deliver
#print axioms JsProof.Test262.CallerPolicy.finishScript
#print axioms JsProof.Test262.CallerPolicy.Execution
#print axioms JsProof.Test262.CallerPolicy.execution
#print axioms JsProof.Test262.CallerPolicy.thrower_first
#print axioms JsProof.Test262.CallerPolicy.twice
#print axioms JsProof.Test262.CallerPolicy.one_or_two
#print axioms JsProof.Test262.CallerPolicy.opaque_fails
#print axioms JsProof.Test262.CallerPolicy.Answer.injective
#print axioms JsProof.Test262.CallerPolicy.access_exact
#print axioms JsProof.Test262.CallerPolicy.truth_left
#print axioms JsProof.Test262.CallerPolicy.reads_iff
#print axioms JsProof.Test262.CallerPolicy.execution_iff
#print axioms JsProof.Test262.CallerPolicy.plainResult
#print axioms JsProof.Test262.CallerPolicy.activeResult
#print axioms JsProof.Test262.CallerPolicy.standard_result
#print axioms JsProof.Test262.CallerPolicy.checked_script
#print axioms JsProof.Test262.CallerPolicy.active_result
#print axioms JsProof.Test262.CallerPolicy.difference
#print axioms JsProof.Test262.CallerPolicy.requirement
#print axioms JsProof.Test262.CallerPolicy.approved
#print axioms JsProof.Test262.CallerPolicy.Effects
#print axioms JsProof.Test262.CallerPolicy.accepted
#print axioms JsProof.Test262.CallerPolicy.Effects.standard_refutes
#print axioms JsProof.Test262.CallerPolicy.Effects.both
#print axioms JsProof.Test262.CallerPolicy.Pass
#print axioms JsProof.Test262.CallerPolicy.verified
#print axioms JsProof.Test262.CallerPolicy.Pass.replay
