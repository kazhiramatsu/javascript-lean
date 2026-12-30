import Test262AnnexEscapeHooks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexEscapeHooks.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example (k : AnnexEscape.Native) : ¬ Runs (.sequence k [] [] []) := by
  intro bad
  cases (sequence_iff.mp bad).1

example : (initial .symbol).extra.log = [] := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return \"%40 #\";}};assert.sameValue(escape(obj),\"%2540%20%23\");" = some true := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return \"%40 #\";}};assert.sameValue(unescape(obj),\"@ #\");" = some true := by kernel_rfl
example : inspect "var s=Symbol(\"\");assert.throws(TypeError,function(){unescape(s);});" = some true := by kernel_rfl
example : inspect "var obj={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){escape(obj);});" = some true := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return function(){};}};assert.throws(TypeError,function(){escape(obj);});" = some true := by kernel_rfl
example : inspect "var log,obj;log=\"\"; obj={toString:function(){log+=\"toString\";},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toString\");log=\"\"; obj={toString:null,valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOf\");log=\"\"; obj={toString:function(){log+=\"toString\";return {};},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toStringvalueOf\");" = some true := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return \"%40 #\";}};assert.sameValue(escape(obj),\"@ #\");" = some false := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return function(){};}};assert.throws(Test262Error,function(){escape(obj);});" = some false := by kernel_rfl
example : inspect "var obj={toString:function(){throw new Test262Error();}};assert.throws(TypeError,function(){escape(obj);});" = some false := by kernel_rfl
example : inspect "var s=Symbol(\"\");assert.throws(Test262Error,function(){unescape(s);});" = some false := by kernel_rfl
example : inspect "var log,obj;log=\"\"; obj={toString:function(){log+=\"toString\";},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toString\");log=\"\"; obj={toString:null,valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOf\");log=\"\"; obj={toString:function(){log+=\"toString\";return {};},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOftoString\");" = some false := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return /*\n*/\"%40 #\";}};assert.sameValue(escape(obj),\"%2540%20%23\");" = none := by kernel_rfl
example : inspect "var obj = {toString(){throw\nnew Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return function(){};}};assert.throws(TypeError,function(){escape(obj);});" = none := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.iterator](){return function(){};}};assert.throws(TypeError,function(){escape(obj);});" = none := by kernel_rfl
example : inspect "var s=Symbol(\"\");assert.throws(TypeError,function(){unescape(obj);});" = none := by kernel_rfl
example : inspect "var log,obj;log=\"\"; obj={toString:function(){log+=\"toString\";},valueOf:function(){log+=\"valueOf\";}}; escape(obj);assert.sameValue(log,\"toString\");log=\"\"; obj={toString:null,valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOf\");log=\"\"; obj={toString:function(){log+=\"toString\";return {};},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toStringvalueOf\");" = none := by kernel_rfl
example : inspect "var log,obj;log=\"\"; obj={toString:function(){log+=\"toString\";},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toString\");log=\"\"; obj={toString:null,valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOf\");log=\"\"; obj={toString:function(){log+=\"toString\";return\n{};},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toStringvalueOf\");" = none := by kernel_rfl
example : inspect "var log,obj;log=\"extra\"; obj={toString:function(){log+=\"toString\";},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toString\");log=\"\"; obj={toString:null,valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOf\");log=\"\"; obj={toString:function(){log+=\"toString\";return {};},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toStringvalueOf\");" = none := by kernel_rfl
example : inspect "var log,obj;log=\"\"; obj={toString:function(){log=\"toString\";},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toString\");log=\"\"; obj={toString:null,valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"valueOf\");log=\"\"; obj={toString:function(){log+=\"toString\";return {};},valueOf:function(){log+=\"valueOf\";}}; unescape(obj);assert.sameValue(log,\"toStringvalueOf\");" = none := by kernel_rfl
example : inspect "var obj={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){escape(obj);});obj.foo();" = none := by kernel_rfl
example : inspect "var obj = {toString(){throw new Test262Error(\"blocked toString\");},valueOf(){throw new Test262Error(\"blocked valueOf\");},[Symbol.toPrimitive](){return /* fine */ \"%40 #\";}};assert.sameValue(unescape(obj),\"@ #\");" = some true := by kernel_rfl

end JsProof.Test262.AnnexEscapeHooks.Tests

#print axioms JsProof.Test262.AnnexEscapeHooks.Order
#print axioms JsProof.Test262.AnnexEscapeHooks.Input
#print axioms JsProof.Test262.AnnexEscapeHooks.Hook
#print axioms JsProof.Test262.AnnexEscapeHooks.Hook.id
#print axioms JsProof.Test262.AnnexEscapeHooks.Hook.args
#print axioms JsProof.Test262.AnnexEscapeHooks.Hook.slot
#print axioms JsProof.Test262.AnnexEscapeHooks.Hook.field
#print axioms JsProof.Test262.AnnexEscapeHooks.Input.receiver
#print axioms JsProof.Test262.AnnexEscapeHooks.Input.literal
#print axioms JsProof.Test262.AnnexEscapeHooks.Journal
#print axioms JsProof.Test262.AnnexEscapeHooks.Store
#print axioms JsProof.Test262.AnnexEscapeHooks.Answer
#print axioms JsProof.Test262.AnnexEscapeHooks.initial
#print axioms JsProof.Test262.AnnexEscapeHooks.record
#print axioms JsProof.Test262.AnnexEscapeHooks.error
#print axioms JsProof.Test262.AnnexEscapeHooks.fresh
#print axioms JsProof.Test262.AnnexEscapeHooks.reply
#print axioms JsProof.Test262.AnnexEscapeHooks.findHook
#print axioms JsProof.Test262.AnnexEscapeHooks.deny
#print axioms JsProof.Test262.AnnexEscapeHooks.conversion
#print axioms JsProof.Test262.AnnexEscapeHooks.ops
#print axioms JsProof.Test262.AnnexEscapeHooks.receiver
#print axioms JsProof.Test262.AnnexEscapeHooks.fresh_effects
#print axioms JsProof.Test262.AnnexEscapeHooks.Output
#print axioms JsProof.Test262.AnnexEscapeHooks.Coerced
#print axioms JsProof.Test262.AnnexEscapeHooks.finish
#print axioms JsProof.Test262.AnnexEscapeHooks.invoke
#print axioms JsProof.Test262.AnnexEscapeHooks.Invocation
#print axioms JsProof.Test262.AnnexEscapeHooks.invoke_iff
#print axioms JsProof.Test262.AnnexEscapeHooks.Invocation.deterministic
#print axioms JsProof.Test262.AnnexEscapeHooks.exact_error
#print axioms JsProof.Test262.AnnexEscapeHooks.symbol_throws
#print axioms JsProof.Test262.AnnexEscapeHooks.rejects_function
#print axioms JsProof.Test262.AnnexEscapeHooks.exotic
#print axioms JsProof.Test262.AnnexEscapeHooks.Order.calls
#print axioms JsProof.Test262.AnnexEscapeHooks.Order.log
#print axioms JsProof.Test262.AnnexEscapeHooks.Order.final
#print axioms JsProof.Test262.AnnexEscapeHooks.order
#print axioms JsProof.Test262.AnnexEscapeHooks.Expect
#print axioms JsProof.Test262.AnnexEscapeHooks.Expect.accepts
#print axioms JsProof.Test262.AnnexEscapeHooks.check
#print axioms JsProof.Test262.AnnexEscapeHooks.Checked
#print axioms JsProof.Test262.AnnexEscapeHooks.check_iff
#print axioms JsProof.Test262.AnnexEscapeHooks.Checked.exact
#print axioms JsProof.Test262.AnnexEscapeHooks.Checked.log
#print axioms JsProof.Test262.AnnexEscapeHooks.Checked.result
#print axioms JsProof.Test262.AnnexEscapeHooks.Program
#print axioms JsProof.Test262.AnnexEscapeHooks.Program.kind
#print axioms JsProof.Test262.AnnexEscapeHooks.approved
#print axioms JsProof.Test262.AnnexEscapeHooks.Runs
#print axioms JsProof.Test262.AnnexEscapeHooks.approved_iff
#print axioms JsProof.Test262.AnnexEscapeHooks.sequence_iff
#print axioms JsProof.Test262.AnnexEscapeHooks.lex
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.native
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.same
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.caught
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.symbol
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.throwHead
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.poison
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.exotic
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.raises
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.log
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.row
#print axioms JsProof.Test262.AnnexEscapeHooks.Read.sequence
#print axioms JsProof.Test262.AnnexEscapeHooks.parse
#print axioms JsProof.Test262.AnnexEscapeHooks.Pass
#print axioms JsProof.Test262.AnnexEscapeHooks.verified
#print axioms JsProof.Test262.AnnexEscapeHooks.Pass.replay
#print axioms JsProof.Test262.AnnexEscapeHooks.Pass.slot
