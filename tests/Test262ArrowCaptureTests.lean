import Test262ArrowCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ArrowCapture.Tests

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false


def frame := "function F(){this.af=_=>{return this;};}var usurper={};var f=new F();"

theorem method_bind :
    accepts .both (frame ++ "assert.sameValue(f.af.bind(usurper)(),f);") = true := by kernel_rfl

theorem no_bound_call :
    accepts .both (frame ++ "assert.sameValue(f.af.bind(usurper),f);") = false := by kernel_rfl

def signature := "function f(){return (arguments)=>arguments;}"

theorem sloppy_shadow :
    accepts .sloppy (signature ++ "assert.sameValue(f(3)(5),5);") = true := by kernel_rfl
theorem strict_shadow :
    accepts .both (signature ++ "assert.sameValue(f(3)(5),5);") = false := by kernel_rfl
theorem outer_result :
    accepts .sloppy (signature ++ "assert.sameValue(f(3)(5),3);") = false := by kernel_rfl
theorem different_receiver :
    accepts .both (frame ++ "assert.sameValue(f.af.call(usurper),usurper);") = false :=
  by kernel_rfl
theorem empty_calls : accepts .both frame = false := by kernel_rfl
theorem no_new :
    accepts .both (frame ++ "assert.sameValue(f.af(),f);F();") = false := by kernel_rfl
theorem invalid_apply :
    accepts .both (frame ++ "assert.sameValue(f.af.apply(usurper,{}),f);") = false :=
  by kernel_rfl

def branch := "function F(){this.af=_=>{if(new.target){return 4;}return 7;};}var f=new F();"
theorem captured_new_target :
    accepts .both (branch ++ "assert.sameValue(f.af(),4);") = true := by kernel_rfl
theorem wrong_target :
    accepts .both (branch ++ "assert.sameValue(f.af(),7);") = false := by kernel_rfl

def callback := "var calls=0;var usurper={};[8].forEach(value=>{calls++;"
  ++ "assert.notSameValue(this,usurper);},usurper);"
theorem array_calls :
    accepts .both (callback ++ "assert.sameValue(calls,1);") = true := by kernel_rfl
theorem array_not_zero :
    accepts .both (callback ++ "assert.sameValue(calls,0);") = false := by kernel_rfl
theorem split_postfix :
    accepts .both ("var calls=0;var usurper={};[8].forEach(value=>{calls/*\n*/++;"
      ++ "assert.notSameValue(this,usurper);},usurper);assert.sameValue(calls,1);") = false :=
  by kernel_rfl
theorem split_arrow :
    accepts .both ("function f(){return (arguments)/*\n*/=>arguments;}"
      ++ "assert.sameValue(f(3)(5),5);") = false := by kernel_rfl
theorem split_return :
    accepts .sloppy ("function f(){return/*\n*/(arguments)=>arguments;}"
      ++ "assert.sameValue(f(3)(5),5);") = false := by kernel_rfl
theorem free_arguments :
    accepts .both ("function f(){var args=arguments;var af=_=>{return arguments;};"
      ++ "return args===af();}assert(f());") = true := by kernel_rfl


end JsProof.Test262.ArrowCapture.Tests

#print axioms JsProof.Test262.ArrowCapture.Home
#print axioms JsProof.Test262.ArrowCapture.Home.target
#print axioms JsProof.Test262.ArrowCapture.Context
#print axioms JsProof.Test262.ArrowCapture.Context.thisEnvironment
#print axioms JsProof.Test262.ArrowCapture.Context.lookup
#print axioms JsProof.Test262.ArrowCapture.Context.push
#print axioms JsProof.Test262.ArrowCapture.skip_lexical
#print axioms JsProof.Test262.ArrowCapture.lookup_agrees
#print axioms JsProof.Test262.ArrowCapture.Body
#print axioms JsProof.Test262.ArrowCapture.Closure
#print axioms JsProof.Test262.ArrowCapture.Body.eval
#print axioms JsProof.Test262.ArrowCapture.Closure.activate
#print axioms JsProof.Test262.ArrowCapture.Closure.invoke
#print axioms JsProof.Test262.ArrowCapture.lexical
#print axioms JsProof.Test262.ArrowCapture.receiver
#print axioms JsProof.Test262.ArrowCapture.new_target
#print axioms JsProof.Test262.ArrowCapture.branch
#print axioms JsProof.Test262.ArrowCapture.inherit_arguments
#print axioms JsProof.Test262.ArrowCapture.bind_arguments
#print axioms JsProof.Test262.ArrowCapture.omit_arguments
#print axioms JsProof.Test262.ArrowCapture.Bound
#print axioms JsProof.Test262.ArrowCapture.Bound.invoke
#print axioms JsProof.Test262.ArrowCapture.bound_receiver
#print axioms JsProof.Test262.ArrowCapture.bound_argument
#print axioms JsProof.Test262.ArrowCapture.Dispatch
#print axioms JsProof.Test262.ArrowCapture.Dispatch.invoke
#print axioms JsProof.Test262.ArrowCapture.dispatch
#print axioms JsProof.Test262.ArrowCapture.Arguments.owner
#print axioms JsProof.Test262.ArrowCapture.Arguments.closure
#print axioms JsProof.Test262.ArrowCapture.Arguments.activation
#print axioms JsProof.Test262.ArrowCapture.Arguments.create
#print axioms JsProof.Test262.ArrowCapture.Arguments.endpoints
#print axioms JsProof.Test262.ArrowCapture.Arguments.same
#print axioms JsProof.Test262.ArrowCapture.Arguments.identical
#print axioms JsProof.Test262.ArrowCapture.Arguments.same_true
#print axioms JsProof.Test262.ArrowCapture.Arguments.shadow
#print axioms JsProof.Test262.ArrowCapture.Arguments.escapes
#print axioms JsProof.Test262.ArrowCapture.Arguments.formal_before_capture
#print axioms JsProof.Test262.ArrowCapture.Memory
#print axioms JsProof.Test262.ArrowCapture.Store
#print axioms JsProof.Test262.ArrowCapture.parent
#print axioms JsProof.Test262.ArrowCapture.initial
#print axioms JsProof.Test262.ArrowCapture.globalId
#print axioms JsProof.Test262.ArrowCapture.protoId
#print axioms JsProof.Test262.ArrowCapture.constructorId
#print axioms JsProof.Test262.ArrowCapture.otherId
#print axioms JsProof.Test262.ArrowCapture.literal
#print axioms JsProof.Test262.ArrowCapture.prepare
#print axioms JsProof.Test262.ArrowCapture.ready
#print axioms JsProof.Test262.ArrowCapture.deny
#print axioms JsProof.Test262.ArrowCapture.closure
#print axioms JsProof.Test262.ArrowCapture.arrow
#print axioms JsProof.Test262.ArrowCapture.arrow_metadata
#print axioms JsProof.Test262.ArrowCapture.save
#print axioms JsProof.Test262.ArrowCapture.store
#print axioms JsProof.Test262.ArrowCapture.Stored
#print axioms JsProof.Test262.ArrowCapture.stored_iff
#print axioms JsProof.Test262.ArrowCapture.assign
#print axioms JsProof.Test262.ArrowCapture.construct
#print axioms JsProof.Test262.ArrowCapture.constructed_iff
#print axioms JsProof.Test262.ArrowCapture.createdId
#print axioms JsProof.Test262.ArrowCapture.receiverObject
#print axioms JsProof.Test262.ArrowCapture.before
#print axioms JsProof.Test262.ArrowCapture.finished
#print axioms JsProof.Test262.ArrowCapture.constructed
#print axioms JsProof.Test262.ArrowCapture.retained
#print axioms JsProof.Test262.ArrowCapture.boundFunction
#print axioms JsProof.Test262.ArrowCapture.Dispatch.lookup
#print axioms JsProof.Test262.ArrowCapture.Dispatch.finish
#print axioms JsProof.Test262.ArrowCapture.bound_fresh
#print axioms JsProof.Test262.ArrowCapture.link
#print axioms JsProof.Test262.ArrowCapture.lookup_link
#print axioms JsProof.Test262.ArrowCapture.run
#print axioms JsProof.Test262.ArrowCapture.Active
#print axioms JsProof.Test262.ArrowCapture.active
#print axioms JsProof.Test262.ArrowCapture.Active.after
#print axioms JsProof.Test262.ArrowCapture.Active.read
#print axioms JsProof.Test262.ArrowCapture.Active.method
#print axioms JsProof.Test262.ArrowCapture.Active.run
#print axioms JsProof.Test262.ArrowCapture.methods
#print axioms JsProof.Test262.ArrowCapture.Active.sequence
#print axioms JsProof.Test262.ArrowCapture.Active.new_target
#print axioms JsProof.Test262.ArrowCapture.Target.noBox
#print axioms JsProof.Test262.ArrowCapture.Target.firstHome
#print axioms JsProof.Test262.ArrowCapture.Target.call_this
#print axioms JsProof.Test262.ArrowCapture.Target.bump
#print axioms JsProof.Test262.ArrowCapture.Target.body
#print axioms JsProof.Test262.ArrowCapture.Target.observed
#print axioms JsProof.Test262.ArrowCapture.Target.body_effect
#print axioms JsProof.Test262.ArrowCapture.Target.viaCall
#print axioms JsProof.Test262.ArrowCapture.Target.viaNew
#print axioms JsProof.Test262.ArrowCapture.Target.second
#print axioms JsProof.Test262.ArrowCapture.Target.run
#print axioms JsProof.Test262.ArrowCapture.Target.middle
#print axioms JsProof.Test262.ArrowCapture.Target.final
#print axioms JsProof.Test262.ArrowCapture.Target.call_step
#print axioms JsProof.Test262.ArrowCapture.Target.new_step
#print axioms JsProof.Test262.ArrowCapture.Target.counted
#print axioms JsProof.Test262.ArrowCapture.Each.other
#print axioms JsProof.Test262.ArrowCapture.Each.method
#print axioms JsProof.Test262.ArrowCapture.Each.arrayProto
#print axioms JsProof.Test262.ArrowCapture.Each.source
#print axioms JsProof.Test262.ArrowCapture.Each.callback
#print axioms JsProof.Test262.ArrowCapture.Each.base
#print axioms JsProof.Test262.ArrowCapture.Each.seed
#print axioms JsProof.Test262.ArrowCapture.Each.input
#print axioms JsProof.Test262.ArrowCapture.Each.prepared
#print axioms JsProof.Test262.ArrowCapture.Each.lexicalThis
#print axioms JsProof.Test262.ArrowCapture.Each.call
#print axioms JsProof.Test262.ArrowCapture.Each.callback_effect
#print axioms JsProof.Test262.ArrowCapture.Each.ops
#print axioms JsProof.Test262.ArrowCapture.Each.request
#print axioms JsProof.Test262.ArrowCapture.Each.invocation
#print axioms JsProof.Test262.ArrowCapture.Each.trail
#print axioms JsProof.Test262.ArrowCapture.Each.traced
#print axioms JsProof.Test262.ArrowCapture.Each.visits_once
#print axioms JsProof.Test262.ArrowCapture.Each.run
#print axioms JsProof.Test262.ArrowCapture.Each.counted
#print axioms JsProof.Test262.ArrowCapture.Mode
#print axioms JsProof.Test262.ArrowCapture.Program
#print axioms JsProof.Test262.ArrowCapture.Program.mode
#print axioms JsProof.Test262.ArrowCapture.collect
#print axioms JsProof.Test262.ArrowCapture.Active.collect
#print axioms JsProof.Test262.ArrowCapture.execute
#print axioms JsProof.Test262.ArrowCapture.Program.actual
#print axioms JsProof.Test262.ArrowCapture.Program.required
#print axioms JsProof.Test262.ArrowCapture.runs
#print axioms JsProof.Test262.ArrowCapture.check
#print axioms JsProof.Test262.ArrowCapture.normalized
#print axioms JsProof.Test262.ArrowCapture.check_iff
#print axioms JsProof.Test262.ArrowCapture.lex
#print axioms JsProof.Test262.ArrowCapture.Read.arrowToken
#print axioms JsProof.Test262.ArrowCapture.Read.under
#print axioms JsProof.Test262.ArrowCapture.Read.returned
#print axioms JsProof.Test262.ArrowCapture.Read.numberResult
#print axioms JsProof.Test262.ArrowCapture.Read.zeroBinding
#print axioms JsProof.Test262.ArrowCapture.Read.declaration
#print axioms JsProof.Test262.ArrowCapture.Read.usurper
#print axioms JsProof.Test262.ArrowCapture.Read.newF
#print axioms JsProof.Test262.ArrowCapture.Read.increment
#print axioms JsProof.Test262.ArrowCapture.Read.counter
#print axioms JsProof.Test262.ArrowCapture.Read.each
#print axioms JsProof.Test262.ArrowCapture.Read.alias
#print axioms JsProof.Test262.ArrowCapture.Read.shadow
#print axioms JsProof.Test262.ArrowCapture.Read.target
#print axioms JsProof.Test262.ArrowCapture.Read.immediate
#print axioms JsProof.Test262.ArrowCapture.Read.assigned
#print axioms JsProof.Test262.ArrowCapture.Read.instantiate
#print axioms JsProof.Test262.ArrowCapture.Read.select
#print axioms JsProof.Test262.ArrowCapture.Read.numeric
#print axioms JsProof.Test262.ArrowCapture.Read.stored
#print axioms JsProof.Test262.ArrowCapture.Read.dispatch
#print axioms JsProof.Test262.ArrowCapture.Read.receivers
#print axioms JsProof.Test262.ArrowCapture.Read.script
#print axioms JsProof.Test262.ArrowCapture.grammar
#print axioms JsProof.Test262.ArrowCapture.read
#print axioms JsProof.Test262.ArrowCapture.read_iff
#print axioms JsProof.Test262.ArrowCapture.Pass
#print axioms JsProof.Test262.ArrowCapture.pass
#print axioms JsProof.Test262.ArrowCapture.pass_both
#print axioms JsProof.Test262.ArrowCapture.replay
#print axioms JsProof.Test262.ArrowCapture.Pass.result
#print axioms JsProof.Test262.ArrowCapture.Pass.sloppy
#print axioms JsProof.Test262.ArrowCapture.Tests.method_bind
#print axioms JsProof.Test262.ArrowCapture.Tests.no_bound_call
#print axioms JsProof.Test262.ArrowCapture.Tests.sloppy_shadow
#print axioms JsProof.Test262.ArrowCapture.Tests.strict_shadow
#print axioms JsProof.Test262.ArrowCapture.Tests.outer_result
#print axioms JsProof.Test262.ArrowCapture.Tests.different_receiver
#print axioms JsProof.Test262.ArrowCapture.Tests.empty_calls
#print axioms JsProof.Test262.ArrowCapture.Tests.no_new
#print axioms JsProof.Test262.ArrowCapture.Tests.invalid_apply
#print axioms JsProof.Test262.ArrowCapture.Tests.captured_new_target
#print axioms JsProof.Test262.ArrowCapture.Tests.wrong_target
#print axioms JsProof.Test262.ArrowCapture.Tests.array_calls
#print axioms JsProof.Test262.ArrowCapture.Tests.array_not_zero
#print axioms JsProof.Test262.ArrowCapture.Tests.split_postfix
#print axioms JsProof.Test262.ArrowCapture.Tests.split_arrow
#print axioms JsProof.Test262.ArrowCapture.Tests.split_return
#print axioms JsProof.Test262.ArrowCapture.Tests.free_arguments
