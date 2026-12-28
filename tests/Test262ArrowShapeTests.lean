import Test262ArrowShape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ArrowShape.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def init := "var arrowFn=()=>{};"
def throws (s : String) := "assert.throws(TypeError,function(){" ++ s ++ ";});"

theorem abrupt : accepts (init ++ throws "arrowFn.arguments={}") = true := by kernel_rfl

theorem broken : accepts (init ++ throws "return/*\n*/arrowFn.caller") = false := by kernel_rfl

theorem getter : accepts (init ++ throws "return arrowFn.caller") = true := by kernel_rfl
theorem no_wrong_assignment :
    accepts (init ++ throws "arrowFn.arguments=foo()") = false := by kernel_rfl
theorem own_absent :
    accepts (init ++ "assert.sameValue(arrowFn.hasOwnProperty('caller'),false,'missing');") =
      true := by kernel_rfl
theorem own_wrong :
    accepts (init ++ "assert.sameValue(arrowFn.hasOwnProperty('caller'),true,'exists');") =
      false := by kernel_rfl
theorem metadata :
    accepts "assert.sameValue('prototype' in (()=>{}),false);" = true := by kernel_rfl
theorem prototype_wrong :
    accepts "assert.sameValue('prototype' in (()=>{}),true);" = false := by kernel_rfl
theorem construct : accepts (throws "new (()=>{})") = true := by kernel_rfl
theorem ordinary_rejected :
    accepts (throws "new (function(){})") = false := by kernel_rfl
theorem trailing :
    accepts (throws "new (()=>{})" ++ "assert(false);") = false := by kernel_rfl
theorem nested : accepts "x=>\r\nx=>x" = true := by kernel_rfl
theorem nested_fn : accepts "x=>function(){};" = true := by kernel_rfl
theorem no_newline : accepts "x=>x\n=>x" = false := by kernel_rfl
theorem no_initial_newline : accepts "x\n=>function(){}" = false := by kernel_rfl
theorem wrong_body : accepts "x=>x=>y" = false := by kernel_rfl
theorem no_shadow : accepts "var assert=()=>{};" = false := by kernel_rfl
theorem empty : accepts "" = false := by kernel_rfl


end JsProof.Test262.ArrowShape.Tests

#print axioms JsProof.Test262.ArrowShape.Body
#print axioms JsProof.Test262.ArrowShape.Body.arity
#print axioms JsProof.Test262.ArrowShape.Body.node
#print axioms JsProof.Test262.ArrowShape.Body.linked
#print axioms JsProof.Test262.ArrowShape.empty_agrees
#print axioms JsProof.Test262.ArrowShape.Body.absent
#print axioms JsProof.Test262.ArrowShape.Layout
#print axioms JsProof.Test262.ArrowShape.Layout.getter
#print axioms JsProof.Test262.ArrowShape.Layout.setter
#print axioms JsProof.Test262.ArrowShape.Layout.poison
#print axioms JsProof.Test262.ArrowShape.Layout.parent
#print axioms JsProof.Test262.ArrowShape.Layout.installed
#print axioms JsProof.Test262.ArrowShape.Log
#print axioms JsProof.Test262.ArrowShape.Store
#print axioms JsProof.Test262.ArrowShape.thrower
#print axioms JsProof.Test262.ArrowShape.realm
#print axioms JsProof.Test262.ArrowShape.Anchored
#print axioms JsProof.Test262.ArrowShape.anchored
#print axioms JsProof.Test262.ArrowShape.Anchored.allocate
#print axioms JsProof.Test262.ArrowShape.Live
#print axioms JsProof.Test262.ArrowShape.create
#print axioms JsProof.Test262.ArrowShape.created
#print axioms JsProof.Test262.ArrowShape.Live.allocate
#print axioms JsProof.Test262.ArrowShape.Live.prototype
#print axioms JsProof.Test262.ArrowShape.Live.inherited
#print axioms JsProof.Test262.ArrowShape.record
#print axioms JsProof.Test262.ArrowShape.invoke
#print axioms JsProof.Test262.ArrowShape.Live.recorded
#print axioms JsProof.Test262.ArrowShape.Live.getter
#print axioms JsProof.Test262.ArrowShape.Live.setter
#print axioms JsProof.Test262.ArrowShape.Action
#print axioms JsProof.Test262.ArrowShape.literal
#print axioms JsProof.Test262.ArrowShape.own
#print axioms JsProof.Test262.ArrowShape.step
#print axioms JsProof.Test262.ArrowShape.Step
#print axioms JsProof.Test262.ArrowShape.step_iff
#print axioms JsProof.Test262.ArrowShape.Action.good
#print axioms JsProof.Test262.ArrowShape.Action.after
#print axioms JsProof.Test262.ArrowShape.Live.action
#print axioms JsProof.Test262.ArrowShape.Live.next
#print axioms JsProof.Test262.ArrowShape.loop
#print axioms JsProof.Test262.ArrowShape.Trace
#print axioms JsProof.Test262.ArrowShape.trace_iff
#print axioms JsProof.Test262.ArrowShape.after
#print axioms JsProof.Test262.ArrowShape.Live.trace
#print axioms JsProof.Test262.ArrowShape.Live.trace_iff
#print axioms JsProof.Test262.ArrowShape.Binding
#print axioms JsProof.Test262.ArrowShape.publish
#print axioms JsProof.Test262.ArrowShape.binding
#print axioms JsProof.Test262.ArrowShape.published
#print axioms JsProof.Test262.ArrowShape.stable
#print axioms JsProof.Test262.ArrowShape.restricted
#print axioms JsProof.Test262.ArrowShape.Restricted
#print axioms JsProof.Test262.ArrowShape.restricted_iff
#print axioms JsProof.Test262.ArrowShape.restricted_result
#print axioms JsProof.Test262.ArrowShape.restricted_all
#print axioms JsProof.Test262.ArrowShape.full
#print axioms JsProof.Test262.ArrowShape.four
#print axioms JsProof.Test262.ArrowShape.Internal
#print axioms JsProof.Test262.ArrowShape.slots
#print axioms JsProof.Test262.ArrowShape.Gate
#print axioms JsProof.Test262.ArrowShape.evaluateNew
#print axioms JsProof.Test262.ArrowShape.no_construct
#print axioms JsProof.Test262.ArrowShape.Query
#print axioms JsProof.Test262.ArrowShape.Answer
#print axioms JsProof.Test262.ArrowShape.Query.answer
#print axioms JsProof.Test262.ArrowShape.ask
#print axioms JsProof.Test262.ArrowShape.Live.answers
#print axioms JsProof.Test262.ArrowShape.compare
#print axioms JsProof.Test262.ArrowShape.compare_iff
#print axioms JsProof.Test262.ArrowShape.Probe
#print axioms JsProof.Test262.ArrowShape.observe
#print axioms JsProof.Test262.ArrowShape.Probed
#print axioms JsProof.Test262.ArrowShape.observe_iff
#print axioms JsProof.Test262.ArrowShape.series
#print axioms JsProof.Test262.ArrowShape.Series
#print axioms JsProof.Test262.ArrowShape.series_iff
#print axioms JsProof.Test262.ArrowShape.Series.correct
#print axioms JsProof.Test262.ArrowShape.Program
#print axioms JsProof.Test262.ArrowShape.Completion
#print axioms JsProof.Test262.ArrowShape.execute
#print axioms JsProof.Test262.ArrowShape.Runs
#print axioms JsProof.Test262.ArrowShape.executed_iff
#print axioms JsProof.Test262.ArrowShape.Runs.deterministic
#print axioms JsProof.Test262.ArrowShape.Effects
#print axioms JsProof.Test262.ArrowShape.result
#print axioms JsProof.Test262.ArrowShape.Runs.value
#print axioms JsProof.Test262.ArrowShape.check
#print axioms JsProof.Test262.ArrowShape.success_iff
#print axioms JsProof.Test262.ArrowShape.check_iff
#print axioms JsProof.Test262.ArrowShape.result_function
#print axioms JsProof.Test262.ArrowShape.lex
#print axioms JsProof.Test262.ArrowShape.Read.arrow
#print axioms JsProof.Test262.ArrowShape.Read.arrow_iff
#print axioms JsProof.Test262.ArrowShape.Read.empty
#print axioms JsProof.Test262.ArrowShape.Read.grouped
#print axioms JsProof.Test262.ArrowShape.Read.lookahead
#print axioms JsProof.Test262.ArrowShape.Read.throws
#print axioms JsProof.Test262.ArrowShape.Read.caught
#print axioms JsProof.Test262.ArrowShape.Read.member
#print axioms JsProof.Test262.ArrowShape.Read.quoted
#print axioms JsProof.Test262.ArrowShape.Read.property
#print axioms JsProof.Test262.ArrowShape.Read.failed
#print axioms JsProof.Test262.ArrowShape.Read.action
#print axioms JsProof.Test262.ArrowShape.Read.named
#print axioms JsProof.Test262.ArrowShape.Read.constructor
#print axioms JsProof.Test262.ArrowShape.Read.extensible
#print axioms JsProof.Test262.ArrowShape.Read.compare
#print axioms JsProof.Test262.ArrowShape.Read.probe
#print axioms JsProof.Test262.ArrowShape.Read.script
#print axioms JsProof.Test262.ArrowShape.parse
#print axioms JsProof.Test262.ArrowShape.parse_iff
#print axioms JsProof.Test262.ArrowShape.Pass
#print axioms JsProof.Test262.ArrowShape.pass_both
#print axioms JsProof.Test262.ArrowShape.replay
#print axioms JsProof.Test262.ArrowShape.Pass.effects
#print axioms JsProof.Test262.ArrowShape.Tests.abrupt
#print axioms JsProof.Test262.ArrowShape.Tests.broken
#print axioms JsProof.Test262.ArrowShape.Tests.getter
#print axioms JsProof.Test262.ArrowShape.Tests.no_wrong_assignment
#print axioms JsProof.Test262.ArrowShape.Tests.own_absent
#print axioms JsProof.Test262.ArrowShape.Tests.own_wrong
#print axioms JsProof.Test262.ArrowShape.Tests.metadata
#print axioms JsProof.Test262.ArrowShape.Tests.prototype_wrong
#print axioms JsProof.Test262.ArrowShape.Tests.construct
#print axioms JsProof.Test262.ArrowShape.Tests.ordinary_rejected
#print axioms JsProof.Test262.ArrowShape.Tests.trailing
#print axioms JsProof.Test262.ArrowShape.Tests.nested
#print axioms JsProof.Test262.ArrowShape.Tests.nested_fn
#print axioms JsProof.Test262.ArrowShape.Tests.no_newline
#print axioms JsProof.Test262.ArrowShape.Tests.no_initial_newline
#print axioms JsProof.Test262.ArrowShape.Tests.wrong_body
#print axioms JsProof.Test262.ArrowShape.Tests.no_shadow
#print axioms JsProof.Test262.ArrowShape.Tests.empty
