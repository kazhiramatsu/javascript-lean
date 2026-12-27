import Test262Reflexivity
import Test262AsyncPatternThrow
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncPatternThrow.Tests


private def verdict (src : String) : String := Id.run do
  let .ok ts := lexAll src | return "unread"
  let some p := parse ts | return "unread"
  if p.check then return "accepted"
  match (prepare p).run (Destructuring.entryState p.call) with
  | none => return "unknown"
  | some (.error _,_) => return "argument"
  | some (.ok v,s) =>
    match (callBody p v).run s with
    | none => return "unsupported"
    | some (.ok _,_) => return "created"
    | some (.error e,_) => return if e = p.expected then "after" else "wrong"

private def src_before_not_after := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);"
theorem before_not_after : verdict src_before_not_after = "accepted" := by kernel_rfl

private def src_outer_default := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({x,y=boom(),zeta=++z}={}){};assert.throws(Test262Error,function(){f();});assert.sameValue(z,0);"
theorem outer_default : verdict src_outer_default = "accepted" := by kernel_rfl

private def src_computed_key := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({[boom()]:x,zeta=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(z,0);"
theorem computed_key : verdict src_computed_key = "accepted" := by kernel_rfl

private def src_poisoned_property := "var n=0;var poisoned=Object.defineProperty({},'x',{get:function(){throw new Test262Error();}});async function* f({x=++n}){};assert.throws(Test262Error,function(){f(poisoned);});assert.sameValue(n,0);"
theorem poisoned_property : verdict src_poisoned_property = "accepted" := by kernel_rfl

private def src_prior_named := "var g=null;var f;f=async function* g({x}){};assert.throws(TypeError,function(){f(g);});"
theorem prior_named : verdict src_prior_named = "accepted" := by kernel_rfl

private def src_method_from_prototype := "class C{async *method({x}){}};var method=C.prototype.method;assert.throws(TypeError,function(){method(null);});"
theorem method_from_prototype : verdict src_method_from_prototype = "accepted" := by kernel_rfl

private def src_next_no_close := "var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){throw new Test262Error();},return:function(){closed+=1;return {};}};};async function* f([x]){};assert.throws(Test262Error,function(){f(iter);});assert.sameValue(closed,0);"
theorem next_no_close : verdict src_next_no_close = "accepted" := by kernel_rfl

private def src_get_no_close := "var poisoned=Object.defineProperty({},'value',{get:function(){throw new Test262Error();}});var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){return poisoned;},return:function(){closed+=1;return {};}};};async function* f([x]){};assert.throws(Test262Error,function(){f(iter);});assert.sameValue(closed,0);"
theorem get_no_close : verdict src_get_no_close = "accepted" := by kernel_rfl

private def src_elision_no_get := "var poisoned=Object.defineProperty({},'value',{get:function(){throw new Test262Error();}});var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){return poisoned;},return:function(){return null;}};};async function* f([,]){};assert.throws(TypeError,function(){f(iter);});assert.sameValue(closed,0);"
theorem elision_no_get : verdict src_elision_no_get = "accepted" := by kernel_rfl

private def src_initializer_closes := "var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){closed+=1;return {};}};};async function* f([x=missing]){};assert.throws(ReferenceError,function(){f(iter);});assert.sameValue(closed,1);"
theorem initializer_closes : verdict src_initializer_closes = "accepted" := by kernel_rfl

private def src_close_preserves_throw := "var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){throw new Test262Error();}};};async function* f([x=missing]){};assert.throws(ReferenceError,function(){f(iter);});assert.sameValue(closed,0);"
theorem close_preserves_throw : verdict src_close_preserves_throw = "accepted" := by kernel_rfl

private def src_invalid_close_preserves_throw := "var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){return null;}};};async function* f([x=missing]){};assert.throws(ReferenceError,function(){f(iter);});assert.sameValue(closed,0);"
theorem invalid_close_preserves_throw : verdict src_invalid_close_preserves_throw = "accepted" := by kernel_rfl

private def src_rest_interrupted := "var n=0;var iter=function*(){n+=1;throw new Test262Error();n+=1;}();async function* f([...xs]){};assert.throws(Test262Error,function(){f(iter);});iter.next();assert.sameValue(n,1);"
theorem rest_interrupted : verdict src_rest_interrupted = "accepted" := by kernel_rfl

private def src_wrong_ctor := "async function* f({x}){};assert.throws(ReferenceError,function(){f(null);});"
theorem wrong_ctor : verdict src_wrong_ctor = "wrong" := by kernel_rfl

private def src_no_throw := "async function* f({x}){};assert.throws(TypeError,function(){f({});});"
theorem no_throw : verdict src_no_throw = "created" := by kernel_rfl

private def src_value_supplied := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({x=boom()}){};assert.throws(Test262Error,function(){f({x:0});});"
theorem value_supplied : verdict src_value_supplied = "created" := by kernel_rfl

private def src_bad_later_read := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,1);"
theorem bad_later_read : verdict src_bad_later_read = "after" := by kernel_rfl

private def src_bad_prior_read := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,0);assert.sameValue(z,0);"
theorem bad_prior_read : verdict src_bad_prior_read = "after" := by kernel_rfl

private def src_bad_cleanup := "var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){return {value:undefined,done:false};},return:function(){closed+=1;return {};}};};async function* f([x=missing]){};assert.throws(ReferenceError,function(){f(iter);});assert.sameValue(closed,0);"
theorem bad_cleanup : verdict src_bad_cleanup = "after" := by kernel_rfl

private def src_missing_cleanup := "var closed=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){throw new Test262Error();},return:function(){closed+=1;return {};}};};async function* f([x]){};assert.throws(Test262Error,function(){f(iter);});assert.sameValue(closed,1);"
theorem missing_cleanup : verdict src_missing_cleanup = "after" := by kernel_rfl

private def src_argument_not_binding := "async function* f({x}){};assert.throws(ReferenceError,function(){f(missing);});"
theorem argument_not_binding : verdict src_argument_not_binding = "argument" := by kernel_rfl

private def src_unrelated_generator := "var iter=function*(){}();async function* f({}){};assert.throws(TypeError,function(){f(null);});iter.next();"
theorem unrelated_generator : verdict src_unrelated_generator = "after" := by kernel_rfl

private def src_no_throw_observer := "async function* f({x}){};f(null);"
theorem no_throw_observer : verdict src_no_throw_observer = "unread" := by kernel_rfl

private def src_wrong_invocation := "async function* f({}){};assert.throws(TypeError,function(){g(null);});"
theorem wrong_invocation : verdict src_wrong_invocation = "unread" := by kernel_rfl

private def src_repeated_binding := "async function* f([x,x]){};assert.throws(TypeError,function(){f(null);});"
theorem repeated_binding : verdict src_repeated_binding = "unread" := by kernel_rfl

private def src_missing_generator := "var n=0;var z=0;function boom(){throw new Test262Error();}async function f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);"
theorem missing_generator : verdict src_missing_generator = "unread" := by kernel_rfl

private def src_missing_async := "var n=0;var z=0;function boom(){throw new Test262Error();}function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);"
theorem missing_async : verdict src_missing_async = "unread" := by kernel_rfl

private def src_async_newline := "var n=0;var z=0;function boom(){throw new Test262Error();}async\nfunction* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);"
theorem async_newline : verdict src_async_newline = "unread" := by kernel_rfl

private def src_body_throw := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){throw new Test262Error();};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);"
theorem body_throw : verdict src_body_throw = "unread" := by kernel_rfl

private def src_request_extra := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({}).next();});assert.sameValue(n,1);assert.sameValue(z,0);"
theorem request_extra : verdict src_request_extra = "unread" := by kernel_rfl

private def src_async_report := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);$DONE();"
theorem async_report : verdict src_async_report = "unread" := by kernel_rfl

private def src_wrong_binding := "class C{async *method({x}){}};var method=C.method;assert.throws(TypeError,function(){method(null);});"
theorem wrong_binding : verdict src_wrong_binding = "unread" := by kernel_rfl

private def src_wrong_static := "class C{static async *method({x}){}};var method=C.prototype.method;assert.throws(TypeError,function(){method(null);});"
theorem wrong_static : verdict src_wrong_static = "unread" := by kernel_rfl

private def src_shadowed_member := "var method=0;class C{async *method({x}){}};var method=C.prototype.method;assert.throws(TypeError,function(){method(null);});"
theorem shadowed_member : verdict src_shadowed_member = "unread" := by kernel_rfl

private def src_inner_name := "var g=null;var f;f=async function* g({x}=g){};assert.throws(TypeError,function(){f();});"
theorem inner_name : verdict src_inner_name = "unread" := by kernel_rfl

private def src_harness_alias := "async function* f({assert}){};assert.throws(TypeError,function(){f(null);});"
theorem harness_alias : verdict src_harness_alias = "unread" := by kernel_rfl

private def src_forbidden_argument := "async function* f({x}){};assert.throws(TypeError,function(){f(arguments);});"
theorem forbidden_argument : verdict src_forbidden_argument = "unread" := by kernel_rfl

private def src_illegal_yield := "async function* f({yield}){};assert.throws(TypeError,function(){f(null);});"
theorem illegal_yield : verdict src_illegal_yield = "unread" := by kernel_rfl

private def src_wrong_helper := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);assert.compareArray(a,b);"
theorem wrong_helper : verdict src_wrong_helper = "unread" := by kernel_rfl

private def src_no_pattern := "async function* f(x=missing){};assert.throws(ReferenceError,function(){f();});"
theorem no_pattern : verdict src_no_pattern = "unread" := by kernel_rfl

private def src_trailing_token := "var n=0;var z=0;function boom(){throw new Test262Error();}async function* f({a=++n,b=boom(),c=++z}){};assert.throws(Test262Error,function(){f({});});assert.sameValue(n,1);assert.sameValue(z,0);x;"
theorem trailing_token : verdict src_trailing_token = "unread" := by kernel_rfl

end JsProof.Test262.AsyncPatternThrow.Tests

#print axioms JsProof.Test262.AsyncPatternThrow.Tokens
#print axioms JsProof.Test262.AsyncPatternThrow.lexAll
#print axioms JsProof.Test262.AsyncPatternThrow.Check
#print axioms JsProof.Test262.AsyncPatternThrow.Form
#print axioms JsProof.Test262.AsyncPatternThrow.Form.model
#print axioms JsProof.Test262.AsyncPatternThrow.Form.site
#print axioms JsProof.Test262.AsyncPatternThrow.Form.reserved
#print axioms JsProof.Test262.AsyncPatternThrow.Program
#print axioms JsProof.Test262.AsyncPatternThrow.counter
#print axioms JsProof.Test262.AsyncPatternThrow.Program.after
#print axioms JsProof.Test262.AsyncPatternThrow.Program.call
#print axioms JsProof.Test262.AsyncPatternThrow.Program.signature
#print axioms JsProof.Test262.AsyncPatternThrow.selected
#print axioms JsProof.Test262.AsyncPatternThrow.Program.arity
#print axioms JsProof.Test262.AsyncPatternThrow.length
#print axioms JsProof.Test262.AsyncPatternThrow.no_construction
#print axioms JsProof.Test262.AsyncPatternThrow.generator
#print axioms JsProof.Test262.AsyncPatternThrow.formOf
#print axioms JsProof.Test262.AsyncPatternThrow.extract
#print axioms JsProof.Test262.AsyncPatternThrow.called
#print axioms JsProof.Test262.AsyncPatternThrow.destructured
#print axioms JsProof.Test262.AsyncPatternThrow.eligible
#print axioms JsProof.Test262.AsyncPatternThrow.counters
#print axioms JsProof.Test262.AsyncPatternThrow.observations
#print axioms JsProof.Test262.AsyncPatternThrow.separate
#print axioms JsProof.Test262.AsyncPatternThrow.parse
#print axioms JsProof.Test262.AsyncPatternThrow.Store
#print axioms JsProof.Test262.AsyncPatternThrow.Val
#print axioms JsProof.Test262.AsyncPatternThrow.prepare
#print axioms JsProof.Test262.AsyncPatternThrow.Prepared
#print axioms JsProof.Test262.AsyncPatternThrow.prepare_iff
#print axioms JsProof.Test262.AsyncPatternThrow.Prepared.unique
#print axioms JsProof.Test262.AsyncPatternThrow.callBody
#print axioms JsProof.Test262.AsyncPatternThrow.capture
#print axioms JsProof.Test262.AsyncPatternThrow.capture_iff
#print axioms JsProof.Test262.AsyncPatternThrow.call_abrupt
#print axioms JsProof.Test262.AsyncPatternThrow.suspended
#print axioms JsProof.Test262.AsyncPatternThrow.interrupted
#print axioms JsProof.Test262.AsyncPatternThrow.Stopped
#print axioms JsProof.Test262.AsyncPatternThrow.interrupted_iff
#print axioms JsProof.Test262.AsyncPatternThrow.Stopped.exact
#print axioms JsProof.Test262.AsyncPatternThrow.Stopped.no_generator
#print axioms JsProof.Test262.AsyncPatternThrow.prep_failure
#print axioms JsProof.Test262.AsyncPatternThrow.unknown_not_failure
#print axioms JsProof.Test262.AsyncPatternThrow.completedCell
#print axioms JsProof.Test262.AsyncPatternThrow.completedCell_iff
#print axioms JsProof.Test262.AsyncPatternThrow.Completed
#print axioms JsProof.Test262.AsyncPatternThrow.completed
#print axioms JsProof.Test262.AsyncPatternThrow.completed_iff
#print axioms JsProof.Test262.AsyncPatternThrow.checkProbe
#print axioms JsProof.Test262.AsyncPatternThrow.probe_iff
#print axioms JsProof.Test262.AsyncPatternThrow.checkCounters
#print axioms JsProof.Test262.AsyncPatternThrow.counters_iff
#print axioms JsProof.Test262.AsyncPatternThrow.Observations
#print axioms JsProof.Test262.AsyncPatternThrow.observe
#print axioms JsProof.Test262.AsyncPatternThrow.observe_iff
#print axioms JsProof.Test262.AsyncPatternThrow.mark
#print axioms JsProof.Test262.AsyncPatternThrow.outer
#print axioms JsProof.Test262.AsyncPatternThrow.recorded
#print axioms JsProof.Test262.AsyncPatternThrow.recorded_state
#print axioms JsProof.Test262.AsyncPatternThrow.read_global
#print axioms JsProof.Test262.AsyncPatternThrow.exhausted
#print axioms JsProof.Test262.AsyncPatternThrow.Completed.probe
#print axioms JsProof.Test262.AsyncPatternThrow.Completed.repeat
#print axioms JsProof.Test262.AsyncPatternThrow.one_counter
#print axioms JsProof.Test262.AsyncPatternThrow.counter_history
#print axioms JsProof.Test262.AsyncPatternThrow.finalState
#print axioms JsProof.Test262.AsyncPatternThrow.Observations.replay
#print axioms JsProof.Test262.AsyncPatternThrow.dispatch_eq
#print axioms JsProof.Test262.AsyncPatternThrow.enter_eq
#print axioms JsProof.Test262.AsyncPatternThrow.Stopped.executed
#print axioms JsProof.Test262.AsyncPatternThrow.Execution
#print axioms JsProof.Test262.AsyncPatternThrow.Execution.shared
#print axioms JsProof.Test262.AsyncPatternThrow.Execution.unique
#print axioms JsProof.Test262.AsyncPatternThrow.Execution.shared_unique
#print axioms JsProof.Test262.AsyncPatternThrow.observed_state
#print axioms JsProof.Test262.AsyncPatternThrow.Program.check
#print axioms JsProof.Test262.AsyncPatternThrow.Program.Passes
#print axioms JsProof.Test262.AsyncPatternThrow.Program.check_iff
#print axioms JsProof.Test262.AsyncPatternThrow.Program.without_throw
#print axioms JsProof.Test262.AsyncPatternThrow.Program.refuted
#print axioms JsProof.Test262.AsyncPatternThrow.Program.created
#print axioms JsProof.Test262.AsyncPatternThrow.Post
#print axioms JsProof.Test262.AsyncPatternThrow.effects
#print axioms JsProof.Test262.AsyncPatternThrow.Execution.complete
#print axioms JsProof.Test262.AsyncPatternThrow.abrupt_iff
#print axioms JsProof.Test262.AsyncPatternThrow.seq_abrupt_iff
#print axioms JsProof.Test262.AsyncPatternThrow.bind_run_assoc
#print axioms JsProof.Test262.AsyncPatternThrow.bind_run_congr
#print axioms JsProof.Test262.AsyncPatternThrow.Entry
#print axioms JsProof.Test262.AsyncPatternThrow.process
#print axioms JsProof.Test262.AsyncPatternThrow.fieldList
#print axioms JsProof.Test262.AsyncPatternThrow.fields_eq
#print axioms JsProof.Test262.AsyncPatternThrow.FieldFault
#print axioms JsProof.Test262.AsyncPatternThrow.process_iff
#print axioms JsProof.Test262.AsyncPatternThrow.first_field_iff
#print axioms JsProof.Test262.AsyncPatternThrow.skip_after_fault
#print axioms JsProof.Test262.AsyncPatternThrow.FailedPull
#print axioms JsProof.Test262.AsyncPatternThrow.collect_failed_iff
#print axioms JsProof.Test262.AsyncPatternThrow.FailedPull.unique
#print axioms JsProof.Test262.AsyncPatternThrow.FailedPull.bound
#print axioms JsProof.Test262.AsyncPatternThrow.next_abrupt
#print axioms JsProof.Test262.AsyncPatternThrow.element_abrupt
#print axioms JsProof.Test262.AsyncPatternThrow.elision_abrupt
#print axioms JsProof.Test262.AsyncPatternThrow.bind_abrupt_closes
#print axioms JsProof.Test262.AsyncPatternThrow.AtPattern
#print axioms JsProof.Test262.AsyncPatternThrow.stopped_iff
#print axioms JsProof.Test262.AsyncPatternThrow.AtPattern.stopped
#print axioms JsProof.Test262.AsyncPatternThrow.AtPattern.fields
#print axioms JsProof.Test262.AsyncPatternThrow.AtPattern.acquisition
#print axioms JsProof.Test262.AsyncPatternThrow.AtPattern.exhausting
#print axioms JsProof.Test262.AsyncPatternThrow.Pass
#print axioms JsProof.Test262.AsyncPatternThrow.pass
#print axioms JsProof.Test262.AsyncPatternThrow.Pass.effects
#print axioms JsProof.Test262.AsyncPatternThrow.post_iff
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.before_not_after
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.outer_default
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.computed_key
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.poisoned_property
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.prior_named
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.method_from_prototype
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.next_no_close
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.get_no_close
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.elision_no_get
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.initializer_closes
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.close_preserves_throw
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.invalid_close_preserves_throw
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.rest_interrupted
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.wrong_ctor
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.no_throw
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.value_supplied
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.bad_later_read
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.bad_prior_read
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.bad_cleanup
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.missing_cleanup
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.argument_not_binding
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.unrelated_generator
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.no_throw_observer
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.wrong_invocation
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.repeated_binding
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.missing_generator
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.missing_async
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.async_newline
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.body_throw
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.request_extra
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.async_report
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.wrong_binding
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.wrong_static
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.shadowed_member
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.inner_name
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.harness_alias
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.forbidden_argument
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.illegal_yield
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.wrong_helper
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.no_pattern
#print axioms JsProof.Test262.AsyncPatternThrow.Tests.trailing_token
