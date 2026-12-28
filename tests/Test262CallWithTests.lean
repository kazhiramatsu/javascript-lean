import Test262CallWith
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.CallWith.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def reassign (want : String) :=
  "var a=7;var __obj={a:13};with(__obj){do{var __func=function(){return a;}}while(0);}" ++
  "delete __obj;var __obj={a:21};with(__obj){result=__func();}" ++
  "if(result!==" ++ want ++ "){throw new Test262Error('changed'+result);}"

theorem retains_original : accepted (reassign "13") = true := by kernel_rfl
theorem not_rebound : accepted (reassign "21") = false := by kernel_rfl

def exception (line tail : String) :=
  "var a=1;var __obj={a:12};with(__obj){try{var __func=function(){return a;}" ++
  line ++ "throw 8;}catch(e){;}}delete __obj;result=__func();" ++
  "if(result!==12){throw new Test262Error('catch'+result);}" ++ tail

theorem automatic_semicolon : accepted (exception "\n" "") = true := by kernel_rfl
theorem no_asi : accepted (exception " " "") = false := by kernel_rfl
theorem residual : accepted (exception ";" "a;") = false := by kernel_rfl

def member (lhs : String) :=
  "var a=4;var __obj={a:5};with(__obj){var __func=function(){return a;}}" ++
  "if(__obj.hasOwnProperty('__func')){throw new Test262Error('x');}" ++
  "if(!(this.hasOwnProperty('__func'))){throw new Test262Error('y');}" ++
  "if(" ++ lhs ++ " in __obj){throw new Test262Error('z');}" ++
  "if(this.__func===undefined){throw new Test262Error('last');}"

theorem function_key : accepted (member "__func") = true := by kernel_rfl
theorem no_string_substitution : accepted (member "'__func'") = false := by kernel_rfl
theorem strict_is_rejected : ¬Pass true (member "__func") := no_strict _


end JsProof.Test262.CallWith.Tests

#print axioms JsProof.Test262.CallWith.Machine
#print axioms JsProof.Test262.CallWith.ReadValue
#print axioms JsProof.Test262.CallWith.read
#print axioms JsProof.Test262.CallWith.save
#print axioms JsProof.Test262.CallWith.resolution
#print axioms JsProof.Test262.CallWith.withName
#print axioms JsProof.Test262.CallWith.restored
#print axioms JsProof.Test262.CallWith.underGlobal
#print axioms JsProof.Test262.CallWith.failedDelete
#print axioms JsProof.Test262.CallWith.denied
#print axioms JsProof.Test262.CallWith.replaceObject
#print axioms JsProof.Test262.CallWith.getResult
#print axioms JsProof.Test262.CallWith.codeAt
#print axioms JsProof.Test262.CallWith.localCall
#print axioms JsProof.Test262.CallWith.Captured.slot
#print axioms JsProof.Test262.CallWith.Captured.globals
#print axioms JsProof.Test262.CallWith.Captured.fresh
#print axioms JsProof.Test262.CallWith.Captured.small
#print axioms JsProof.Test262.CallWith.Captured.captureA
#print axioms JsProof.Test262.CallWith.Captured.destination
#print axioms JsProof.Test262.CallWith.Captured.first
#print axioms JsProof.Test262.CallWith.Captured.placement
#print axioms JsProof.Test262.CallWith.Captured.caught
#print axioms JsProof.Test262.CallWith.Captured.abrupt
#print axioms JsProof.Test262.CallWith.Captured.nested
#print axioms JsProof.Test262.CallWith.Captured.nestedClose
#print axioms JsProof.Test262.CallWith.Captured.nestedAbrupt
#print axioms JsProof.Test262.CallWith.Captured.code
#print axioms JsProof.Test262.CallWith.Captured.on_throw
#print axioms JsProof.Test262.CallWith.Captured.nesting
#print axioms JsProof.Test262.CallWith.Captured.run
#print axioms JsProof.Test262.CallWith.Captured.after
#print axioms JsProof.Test262.CallWith.Captured.doOnce
#print axioms JsProof.Test262.CallWith.Captured.breakNow
#print axioms JsProof.Test262.CallWith.Captured.whileBreak
#print axioms JsProof.Test262.CallWith.Captured.single
#print axioms JsProof.Test262.CallWith.Captured.changed
#print axioms JsProof.Test262.CallWith.Captured.distinct
#print axioms JsProof.Test262.CallWith.Captured.replace
#print axioms JsProof.Test262.CallWith.Captured.retain
#print axioms JsProof.Test262.CallWith.Captured.prior
#print axioms JsProof.Test262.CallWith.Captured.firstVersion
#print axioms JsProof.Test262.CallWith.Captured.secondVersion
#print axioms JsProof.Test262.CallWith.Captured.fresh_bindings
#print axioms JsProof.Test262.CallWith.Captured.twice
#print axioms JsProof.Test262.CallWith.Captured.third_ignored
#print axioms JsProof.Test262.CallWith.FunctionKey.spelling
#print axioms JsProof.Test262.CallWith.FunctionKey.opens
#print axioms JsProof.Test262.CallWith.FunctionKey.paren
#print axioms JsProof.Test262.CallWith.FunctionKey.keys
#print axioms JsProof.Test262.CallWith.FunctionKey.clean
#print axioms JsProof.Test262.CallWith.FunctionKey.disjoint
#print axioms JsProof.Test262.CallWith.FunctionKey.run
#print axioms JsProof.Test262.CallWith.FunctionKey.universal
#print axioms JsProof.Test262.CallWith.Callee.initial
#print axioms JsProof.Test262.CallWith.Callee.context
#print axioms JsProof.Test262.CallWith.Callee.writeName
#print axioms JsProof.Test262.CallWith.Callee.retrieve
#print axioms JsProof.Test262.CallWith.Callee.done
#print axioms JsProof.Test262.CallWith.Callee.body
#print axioms JsProof.Test262.CallWith.Callee.invoke
#print axioms JsProof.Test262.CallWith.Callee.after
#print axioms JsProof.Test262.CallWith.Callee.own_changed
#print axioms JsProof.Test262.CallWith.Callee.run
#print axioms JsProof.Test262.CallWith.Callee.observations
#print axioms JsProof.Test262.CallWith.Exit.initial
#print axioms JsProof.Test262.CallWith.Exit.activation
#print axioms JsProof.Test262.CallWith.Exit.replace
#print axioms JsProof.Test262.CallWith.Exit.leave
#print axioms JsProof.Test262.CallWith.Exit.body
#print axioms JsProof.Test262.CallWith.Exit.invoke
#print axioms JsProof.Test262.CallWith.Exit.location
#print axioms JsProof.Test262.CallWith.Exit.restore
#print axioms JsProof.Test262.CallWith.Exit.fromCall
#print axioms JsProof.Test262.CallWith.Exit.raised
#print axioms JsProof.Test262.CallWith.Exit.caught
#print axioms JsProof.Test262.CallWith.Exit.exit
#print axioms JsProof.Test262.CallWith.Exit.callable
#print axioms JsProof.Test262.CallWith.Exit.run
#print axioms JsProof.Test262.CallWith.Exit.observed
#print axioms JsProof.Test262.CallWith.Mutation
#print axioms JsProof.Test262.CallWith.Twice
#print axioms JsProof.Test262.CallWith.Program
#print axioms JsProof.Test262.CallWith.singleton
#print axioms JsProof.Test262.CallWith.execute
#print axioms JsProof.Test262.CallWith.Program.actual
#print axioms JsProof.Test262.CallWith.Program.required
#print axioms JsProof.Test262.CallWith.runs
#print axioms JsProof.Test262.CallWith.Observed
#print axioms JsProof.Test262.CallWith.check
#print axioms JsProof.Test262.CallWith.check_iff
#print axioms JsProof.Test262.CallWith.lex
#print axioms JsProof.Test262.CallWith.Read.ret
#print axioms JsProof.Test262.CallWith.Read.thrown
#print axioms JsProof.Test262.CallWith.Read.anon
#print axioms JsProof.Test262.CallWith.Read.closure
#print axioms JsProof.Test262.CallWith.Read.constant
#print axioms JsProof.Test262.CallWith.Read.withObject
#print axioms JsProof.Test262.CallWith.Read.catcher
#print axioms JsProof.Test262.CallWith.Read.transfer
#print axioms JsProof.Test262.CallWith.Read.callee
#print axioms JsProof.Test262.CallWith.Read.a
#print axioms JsProof.Test262.CallWith.Read.obj
#print axioms JsProof.Test262.CallWith.Read.base
#print axioms JsProof.Test262.CallWith.Read.bindClosure
#print axioms JsProof.Test262.CallWith.Read.call
#print axioms JsProof.Test262.CallWith.Read.assignCall
#print axioms JsProof.Test262.CallWith.Read.dropVar
#print axioms JsProof.Test262.CallWith.Read.placement
#print axioms JsProof.Test262.CallWith.Read.caught
#print axioms JsProof.Test262.CallWith.Read.replace
#print axioms JsProof.Test262.CallWith.Read.own
#print axioms JsProof.Test262.CallWith.Read.membership
#print axioms JsProof.Test262.CallWith.Read.twice
#print axioms JsProof.Test262.CallWith.grammar
#print axioms JsProof.Test262.CallWith.parse
#print axioms JsProof.Test262.CallWith.parse_iff
#print axioms JsProof.Test262.CallWith.Pass
#print axioms JsProof.Test262.CallWith.pass_sloppy
#print axioms JsProof.Test262.CallWith.replay
#print axioms JsProof.Test262.CallWith.Pass.result
#print axioms JsProof.Test262.CallWith.no_strict
#print axioms JsProof.Test262.CallWith.Tests.retains_original
#print axioms JsProof.Test262.CallWith.Tests.not_rebound
#print axioms JsProof.Test262.CallWith.Tests.automatic_semicolon
#print axioms JsProof.Test262.CallWith.Tests.no_asi
#print axioms JsProof.Test262.CallWith.Tests.residual
#print axioms JsProof.Test262.CallWith.Tests.function_key
#print axioms JsProof.Test262.CallWith.Tests.no_string_substitution
#print axioms JsProof.Test262.CallWith.Tests.strict_is_rejected
