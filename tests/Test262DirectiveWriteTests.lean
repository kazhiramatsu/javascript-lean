import Test262DirectiveWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.DirectiveWrite.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "function fun(){test262unresolvable=null;'use strict'\nassert.sameValue(test262unresolvable,null,\"check\");}fun();" = some true := by kernel_rfl
example : inspect "function testcase(){'use strict'\nfunction fun(){test262unresolvable=null;}assert.throws(ReferenceError,function(){fun();});}testcase();" = some true := by kernel_rfl
example : inspect "function fun(){test262unresolvable=null;}assert.throws(ReferenceError,function(){fun();});" = some false := by kernel_rfl
example : inspect "(function(){test262unresolvable=null;assert.sameValue(test262unresolvable,null,\"check\");'use strict'\n})();" = some true := by kernel_rfl
example : inspect "function testcase(){'use strict'\nassert.throws(ReferenceError,function(){test262unresolvable=null;});}testcase();" = some true := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){test262unresolvable=null;});" = some false := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){'use strict'\ntest262unresolvable=null;});" = some true := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){'use\\u0020strict'\ntest262unresolvable=null;});" = some false := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){'use strict'\nvar obj={};Object.defineProperty(obj,'accProperty',{get:function(){test262unresolvable=null;return 11;}});var temp=obj.accProperty===11;});" = some true := by kernel_rfl
example : inspect "var data='data';assert.throws(ReferenceError,function(){var obj={};Object.defineProperty(obj,'accProperty',{set:function(value){'use strict'\ntest262unresolvable=null;data=value;}});obj.accProperty='overrideData';});assert.sameValue(data,'data');" = some true := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){var obj={};Object.defineProperty(obj,'accProperty',{set:function(){'use strict'\ntest262unresolvable=null;return 11;}});obj.accProperty='overrideData';});" = some true := by kernel_rfl
example : inspect "var obj={};var data;Object.defineProperty(obj,'accProperty',{set:function(value){var _10_1_1_28_s={a:1,a:2};data=value;'use strict'\n}});obj.accProperty='overrideData';assert.sameValue(data,'overrideData');" = some true := by kernel_rfl
example : inspect "var obj={};Object.defineProperty(obj,'accProperty',{get:function(){test262unresolvable=null;'use strict'\nreturn 11;}});assert.sameValue(obj.accProperty,11);assert.sameValue(test262unresolvable,null,\"check\");" = some true := by kernel_rfl
example : inspect "var obj={};Object.defineProperty(obj,'accProperty',{get:function(){test262unresolvable=null;'use strict'\nreturn\n11;}});assert.sameValue(obj.accProperty,11);assert.sameValue(test262unresolvable,null,\"check\");" = none := by kernel_rfl
example : inspect "function fun(){'use strict'\ntest262unresolvable=null;'use strict'\nassert.sameValue(test262unresolvable,null,\"check\");}fun();" = some false := by kernel_rfl
example : inspect "var data='data';assert.throws(ReferenceError,function(){var obj={};Object.defineProperty(obj,'accProperty',{set:function(value){'use strict'\ntest262unresolvable=null;data=null;}});obj.accProperty='overrideData';});assert.sameValue(data,'data');" = none := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){'use strict'\nvar obj={};Object.defineProperty(obj,'accProperty',{get:function(){test262unresolvable=null;return 11;}});var temp=obj.accProperty===12;});" = none := by kernel_rfl
example : inspect "var data='data';assert.throws(TypeError,function(){var obj={};Object.defineProperty(obj,'accProperty',{set:function(value){'use strict'\ntest262unresolvable=null;data=value;}});obj.accProperty='overrideData';});assert.sameValue(data,'data');" = none := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){var obj={};Object.defineProperty(obj,'accProperty',{get:function(){test262unresolvable=null;return 11;}});var temp=obj.accProperty===11;});" = some false := by kernel_rfl
example : inspect "var data='data';assert.throws(ReferenceError,function(){var obj={};Object.defineProperty(obj,'accProperty',{set:function(value){test262unresolvable=null;data=value;}});obj.accProperty='overrideData';});assert.sameValue(data,'data');" = some false := by kernel_rfl
example : inspect "var obj={};var data;Object.defineProperty(obj,'accProperty',{set:function(value){var _10_1_1_28_s={a:1,b:2};data=value;'use strict'\n}});obj.accProperty='overrideData';assert.sameValue(data,'overrideData');" = none := by kernel_rfl
example : inspect "assert.throws(ReferenceError,function(){var obj={};Object.defineProperty(obj,'accProperty',{set:function(){'use strict'\ntest262unresolvable=null;data=value;}});obj.accProperty='overrideData';});" = none := by kernel_rfl
example : inspect "(function(){test262unresolvable=null;assert.sameValue(test262unresolvable,null,\"check\");'use strict'\n})();y=12;" = none := by kernel_rfl

end JsProof.Test262.DirectiveWrite.Tests

#print axioms JsProof.Test262.DirectiveWrite.V
#print axioms JsProof.Test262.DirectiveWrite.Event
#print axioms JsProof.Test262.DirectiveWrite.Memory
#print axioms JsProof.Test262.DirectiveWrite.World
#print axioms JsProof.Test262.DirectiveWrite.target
#print axioms JsProof.Test262.DirectiveWrite.nilValue
#print axioms JsProof.Test262.DirectiveWrite.noAccessor
#print axioms JsProof.Test262.DirectiveWrite.proto
#print axioms JsProof.Test262.DirectiveWrite.exception
#print axioms JsProof.Test262.DirectiveWrite.reference
#print axioms JsProof.Test262.DirectiveWrite.context
#print axioms JsProof.Test262.DirectiveWrite.scope
#print axioms JsProof.Test262.DirectiveWrite.assignment
#print axioms JsProof.Test262.DirectiveWrite.put
#print axioms JsProof.Test262.DirectiveWrite.strict_error
#print axioms JsProof.Test262.DirectiveWrite.sloppy_create
#print axioms JsProof.Test262.DirectiveWrite.identified
#print axioms JsProof.Test262.DirectiveWrite.Action
#print axioms JsProof.Test262.DirectiveWrite.dataName
#print axioms JsProof.Test262.DirectiveWrite.acc
#print axioms JsProof.Test262.DirectiveWrite.text
#print axioms JsProof.Test262.DirectiveWrite.old
#print axioms JsProof.Test262.DirectiveWrite.next
#print axioms JsProof.Test262.DirectiveWrite.Action.globals
#print axioms JsProof.Test262.DirectiveWrite.Action.fields
#print axioms JsProof.Test262.DirectiveWrite.Action.target
#print axioms JsProof.Test262.DirectiveWrite.installed
#print axioms JsProof.Test262.DirectiveWrite.start
#print axioms JsProof.Test262.DirectiveWrite.repeated
#print axioms JsProof.Test262.DirectiveWrite.duplicate
#print axioms JsProof.Test262.DirectiveWrite.save
#print axioms JsProof.Test262.DirectiveWrite.later
#print axioms JsProof.Test262.DirectiveWrite.body
#print axioms JsProof.Test262.DirectiveWrite.entered
#print axioms JsProof.Test262.DirectiveWrite.dispatch
#print axioms JsProof.Test262.DirectiveWrite.execute
#print axioms JsProof.Test262.DirectiveWrite.event
#print axioms JsProof.Test262.DirectiveWrite.called
#print axioms JsProof.Test262.DirectiveWrite.resolved
#print axioms JsProof.Test262.DirectiveWrite.global_step
#print axioms JsProof.Test262.DirectiveWrite.aborts
#print axioms JsProof.Test262.DirectiveWrite.normal
#print axioms JsProof.Test262.DirectiveWrite.created
#print axioms JsProof.Test262.DirectiveWrite.updated
#print axioms JsProof.Test262.DirectiveWrite.after
#print axioms JsProof.Test262.DirectiveWrite.completion
#print axioms JsProof.Test262.DirectiveWrite.runs
#print axioms JsProof.Test262.DirectiveWrite.trace
#print axioms JsProof.Test262.DirectiveWrite.interrupt
#print axioms JsProof.Test262.DirectiveWrite.skipped_save
#print axioms JsProof.Test262.DirectiveWrite.published
#print axioms JsProof.Test262.DirectiveWrite.ordinary_literal
#print axioms JsProof.Test262.DirectiveWrite.OutcomeSeen
#print axioms JsProof.Test262.DirectiveWrite.observed
#print axioms JsProof.Test262.DirectiveWrite.Program
#print axioms JsProof.Test262.DirectiveWrite.Program.strict
#print axioms JsProof.Test262.DirectiveWrite.approved
#print axioms JsProof.Test262.DirectiveWrite.Observed
#print axioms JsProof.Test262.DirectiveWrite.approved_iff
#print axioms JsProof.Test262.DirectiveWrite.Observed.propagates
#print axioms JsProof.Test262.DirectiveWrite.Observed.publishes
#print axioms JsProof.Test262.DirectiveWrite.lex
#print axioms JsProof.Test262.DirectiveWrite.nullWrite
#print axioms JsProof.Test262.DirectiveWrite.same
#print axioms JsProof.Test262.DirectiveWrite.nullAssert
#print axioms JsProof.Test262.DirectiveWrite.trapped
#print axioms JsProof.Test262.DirectiveWrite.closeTrap
#print axioms JsProof.Test262.DirectiveWrite.funCall
#print axioms JsProof.Test262.DirectiveWrite.directBody
#print axioms JsProof.Test262.DirectiveWrite.named
#print axioms JsProof.Test262.DirectiveWrite.literal
#print axioms JsProof.Test262.DirectiveWrite.callback
#print axioms JsProof.Test262.DirectiveWrite.nested
#print axioms JsProof.Test262.DirectiveWrite.literalText
#print axioms JsProof.Test262.DirectiveWrite.beginObject
#print axioms JsProof.Test262.DirectiveWrite.openDescriptor
#print axioms JsProof.Test262.DirectiveWrite.closeDescriptor
#print axioms JsProof.Test262.DirectiveWrite.writeProperty
#print axioms JsProof.Test262.DirectiveWrite.dataWrite
#print axioms JsProof.Test262.DirectiveWrite.dataCheck
#print axioms JsProof.Test262.DirectiveWrite.accessorHead
#print axioms JsProof.Test262.DirectiveWrite.duplicateScript
#print axioms JsProof.Test262.DirectiveWrite.getOrSet
#print axioms JsProof.Test262.DirectiveWrite.trappedAccessor
#print axioms JsProof.Test262.DirectiveWrite.parse
#print axioms JsProof.Test262.DirectiveWrite.Pass
#print axioms JsProof.Test262.DirectiveWrite.verified
#print axioms JsProof.Test262.DirectiveWrite.Pass.replay
#print axioms JsProof.Test262.DirectiveWrite.no_injected_directive
