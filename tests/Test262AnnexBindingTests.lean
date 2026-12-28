import Test262AnnexBinding
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexBinding.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def changedParam (expected : String) :=
  "var init,after;(function(f){eval('init=f;if(true)function f(){}after=f;');}(7));" ++
  "assert.sameValue(init," ++ expected ++ ");assert.sameValue(typeof after,'function');"

def lexical (afterValue : String) :=
  "var init,after;(function(){eval('let f=9;init=f;{function f(){}}after=f;');}());" ++
  "assert.sameValue(init,9);assert.sameValue(after," ++ afterValue ++ ");"

def handler (parameter thrown : String) :=
  "(0,eval)('assert.sameValue(f,undefined);try{throw " ++ thrown ++ ";}catch(" ++
  parameter ++ "){{function f(){return 35;}}}assert.sameValue(typeof f,\"function\");" ++
  "assert.sameValue(f(),35);');"

theorem parameter :
    accepted (changedParam "7") = true := by kernel_rfl
theorem simple :
    accepted (handler "f" "null") = true := by kernel_rfl

theorem stable : accepted (lexical "9") = true := by kernel_rfl
theorem escaped : accepted (lexical "'function'") = false := by kernel_rfl
theorem reset : accepted (changedParam "undefined") = false := by kernel_rfl
theorem wrong_pattern : accepted (handler "{f}" "null") = false := by kernel_rfl
theorem newline : accepted (handler "f" "\\nnull") = false := by kernel_rfl
theorem extra : accepted (handler "f" "null" ++ "f();") = false := by kernel_rfl
theorem fresh :
    accepted ("var init,changed;(function(){eval('init=f;f=4;changed=f;{function f(){}}');}());" ++
       "assert.sameValue(init,undefined);assert.sameValue(changed,4);" ++
       "assert.throws(ReferenceError,function(){f;});") = true := by kernel_rfl
theorem strict_banned (src : String) : ¬Pass true src := no_strict src

end JsProof.Test262.AnnexBinding.Tests

#print axioms JsProof.Test262.AnnexBinding.f
#print axioms JsProof.Test262.AnnexBinding.other
#print axioms JsProof.Test262.AnnexBinding.localState
#print axioms JsProof.Test262.AnnexBinding.initialized
#print axioms JsProof.Test262.AnnexBinding.parameter
#print axioms JsProof.Test262.AnnexBinding.with_parameter
#print axioms JsProof.Test262.AnnexBinding.empty_caller
#print axioms JsProof.Test262.AnnexBinding.simple_catch
#print axioms JsProof.Test262.AnnexBinding.before_catch
#print axioms JsProof.Test262.AnnexBinding.lexical
#print axioms JsProof.Test262.AnnexBinding.mutable
#print axioms JsProof.Test262.AnnexBinding.twoSlots
#print axioms JsProof.Test262.AnnexBinding.snapshot
#print axioms JsProof.Test262.AnnexBinding.complete
#print axioms JsProof.Test262.AnnexBinding.stored
#print axioms JsProof.Test262.AnnexBinding.publishTo
#print axioms JsProof.Test262.AnnexBinding.published
#print axioms JsProof.Test262.AnnexBinding.into_local
#print axioms JsProof.Test262.AnnexBinding.into_binding
#print axioms JsProof.Test262.AnnexBinding.into_lexical
#print axioms JsProof.Test262.AnnexBinding.catchHandler
#print axioms JsProof.Test262.AnnexBinding.handler_publishes
#print axioms JsProof.Test262.AnnexBinding.caught
#print axioms JsProof.Test262.AnnexBinding.recognizable
#print axioms JsProof.Test262.AnnexBinding.Output
#print axioms JsProof.Test262.AnnexBinding.two
#print axioms JsProof.Test262.AnnexBinding.direct_pair
#print axioms JsProof.Test262.AnnexBinding.function_pair
#print axioms JsProof.Test262.AnnexBinding.withParam
#print axioms JsProof.Test262.AnnexBinding.paramResult
#print axioms JsProof.Test262.AnnexBinding.parameter_reads
#print axioms JsProof.Test262.AnnexBinding.newBinding
#print axioms JsProof.Test262.AnnexBinding.initResult
#print axioms JsProof.Test262.AnnexBinding.fresh_reads
#print axioms JsProof.Test262.AnnexBinding.no_leak
#print axioms JsProof.Test262.AnnexBinding.snapshots_disjoint
#print axioms JsProof.Test262.AnnexBinding.throwValue
#print axioms JsProof.Test262.AnnexBinding.withCatch
#print axioms JsProof.Test262.AnnexBinding.catchResult
#print axioms JsProof.Test262.AnnexBinding.catch_reads
#print axioms JsProof.Test262.AnnexBinding.withLet
#print axioms JsProof.Test262.AnnexBinding.letResult
#print axioms JsProof.Test262.AnnexBinding.let_reads
#print axioms JsProof.Test262.AnnexBinding.Experiment
#print axioms JsProof.Test262.AnnexBinding.Program
#print axioms JsProof.Test262.AnnexBinding.run
#print axioms JsProof.Test262.AnnexBinding.result
#print axioms JsProof.Test262.AnnexBinding.result_eq
#print axioms JsProof.Test262.AnnexBinding.check
#print axioms JsProof.Test262.AnnexBinding.Observed
#print axioms JsProof.Test262.AnnexBinding.check_iff
#print axioms JsProof.Test262.AnnexBinding.claim
#print axioms JsProof.Test262.AnnexBinding.voidBranch
#print axioms JsProof.Test262.AnnexBinding.numeric
#print axioms JsProof.Test262.AnnexBinding.simpleCatch
#print axioms JsProof.Test262.AnnexBinding.scriptLet
#print axioms JsProof.Test262.AnnexBinding.capture
#print axioms JsProof.Test262.AnnexBinding.procedureLet
#print axioms JsProof.Test262.AnnexBinding.callArgument
#print axioms JsProof.Test262.AnnexBinding.callFresh
#print axioms JsProof.Test262.AnnexBinding.Caller
#print axioms JsProof.Test262.AnnexBinding.readCode
#print axioms JsProof.Test262.AnnexBinding.Call
#print axioms JsProof.Test262.AnnexBinding.throwsReference
#print axioms JsProof.Test262.AnnexBinding.captureCall
#print axioms JsProof.Test262.AnnexBinding.source
#print axioms JsProof.Test262.AnnexBinding.parse
#print axioms JsProof.Test262.AnnexBinding.linked
#print axioms JsProof.Test262.AnnexBinding.lex
#print axioms JsProof.Test262.AnnexBinding.Pass
#print axioms JsProof.Test262.AnnexBinding.pass_sloppy
#print axioms JsProof.Test262.AnnexBinding.replay
#print axioms JsProof.Test262.AnnexBinding.no_strict
#print axioms JsProof.Test262.AnnexBinding.Pass.argument
#print axioms JsProof.Test262.AnnexBinding.Tests.parameter
#print axioms JsProof.Test262.AnnexBinding.Tests.simple
#print axioms JsProof.Test262.AnnexBinding.Tests.stable
#print axioms JsProof.Test262.AnnexBinding.Tests.escaped
#print axioms JsProof.Test262.AnnexBinding.Tests.reset
#print axioms JsProof.Test262.AnnexBinding.Tests.wrong_pattern
#print axioms JsProof.Test262.AnnexBinding.Tests.newline
#print axioms JsProof.Test262.AnnexBinding.Tests.extra
#print axioms JsProof.Test262.AnnexBinding.Tests.fresh
#print axioms JsProof.Test262.AnnexBinding.Tests.strict_banned
