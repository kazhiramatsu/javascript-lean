import Test262AnnexBarrier
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexBarrier.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def missing := "assert.throws(ReferenceError,function(){f;});assert.sameValue(typeof f,'undefined');"
def hidden (s : String) := missing ++ s ++ missing
def caller (s : String) := "(function(){" ++ s ++ "}());"
def exposed (s : String) :=
  "assert.sameValue(f,undefined);" ++ s ++
  "assert.sameValue(typeof f,'function');assert.sameValue(f(),9);"
def lexical := "{function f(){return 9;}}"
def simple := "try{throw null;}catch(f){" ++ lexical ++ "}"
def pattern := "try{throw {};}catch({f}){" ++ lexical ++ "}"

theorem block : test (hidden "{let f=2;{function f(){}}}") = true := by kernel_rfl
theorem counted : test (hidden "for(let f;;){if(true)function f(){} break;}") = true := by kernel_rfl
theorem keys : test (caller (hidden "for(let f in {key:1}){if(false);else function f(){}}")) = true := by kernel_rfl
theorem values : test (hidden "for(let f of [0]){switch(1){case 1:function f(){}}}") = true := by kernel_rfl
theorem switched : test (hidden "switch(0){default:let f;switch(1){default:function f(){}}}") = true := by kernel_rfl
theorem catchKey : test (hidden pattern) = true := by kernel_rfl
theorem caught : test (exposed simple) = true := by kernel_rfl
theorem alternate : test (caller (exposed
    "try{throw null;}catch(f){if(false)function _f(){}else function f(){return 9;}}")) = true := by kernel_rfl

theorem parameter : eligible [.namedCatch .f,.parameter .f] .f = false := by kernel_rfl
theorem unrelated : eligible [.block .alternate,.namedCatch .f] .f = true := by kernel_rfl
theorem wrongPattern : test (exposed pattern) = false := by kernel_rfl
theorem wrongCatch : test (hidden simple) = false := by kernel_rfl
theorem wrongReturn : test (exposed "try{throw null;}catch(f){{function f(){return 8;}}}") = false := by kernel_rfl
theorem throwLine : test (exposed "try{throw\nnull;}catch(f){{function f(){return 9;}}}") = false := by kernel_rfl
theorem returnLine : test (exposed "try{throw null;}catch(f){{function f(){return\n9;}}}") = false := by kernel_rfl
theorem noBreak : test (hidden "for(let f;;){{function f(){}}}") = false := by kernel_rfl
theorem inactive : test (hidden "{let f=1;if(true)function f(){}else function _f(){x();}}") = false := by kernel_rfl
theorem wrongName : test (hidden "{let x=2;{function f(){}}}") = false := by kernel_rfl
theorem suffix : test (caller (hidden pattern) ++ "f();") = false := by kernel_rfl
theorem extra : test ("assert.throws(TypeError,function(){f;});" ++ hidden pattern) = false := by kernel_rfl
theorem missingEnd : test (missing ++ pattern) = false := by kernel_rfl


end JsProof.Test262.AnnexBarrier.Tests

#print axioms JsProof.Test262.AnnexBarrier.Layer
#print axioms JsProof.Test262.AnnexBarrier.Layer.conflict
#print axioms JsProof.Test262.AnnexBarrier.eligible
#print axioms JsProof.Test262.AnnexBarrier.Eligible
#print axioms JsProof.Test262.AnnexBarrier.eligible_iff
#print axioms JsProof.Test262.AnnexBarrier.named_catch
#print axioms JsProof.Test262.AnnexBarrier.destructured
#print axioms JsProof.Test262.AnnexBarrier.formal
#print axioms JsProof.Test262.AnnexBarrier.names
#print axioms JsProof.Test262.AnnexBarrier.names_iff
#print axioms JsProof.Test262.AnnexBarrier.main_iff
#print axioms JsProof.Test262.AnnexBarrier.prepare
#print axioms JsProof.Test262.AnnexBarrier.prepare_iff
#print axioms JsProof.Test262.AnnexBarrier.enterBlock
#print axioms JsProof.Test262.AnnexBarrier.Entered
#print axioms JsProof.Test262.AnnexBarrier.enter_iff
#print axioms JsProof.Test262.AnnexBarrier.Entered.call
#print axioms JsProof.Test262.AnnexBarrier.Entered.framed
#print axioms JsProof.Test262.AnnexBarrier.Entered.published
#print axioms JsProof.Test262.AnnexBarrier.Entered.checked
#print axioms JsProof.Test262.AnnexBarrier.Scope
#print axioms JsProof.Test262.AnnexBarrier.Scope.path
#print axioms JsProof.Test262.AnnexBarrier.Scope.bound
#print axioms JsProof.Test262.AnnexBarrier.eligible_main
#print axioms JsProof.Test262.AnnexBarrier.alternate
#print axioms JsProof.Test262.AnnexBarrier.alternate_iff
#print axioms JsProof.Test262.AnnexBarrier.receiver
#print axioms JsProof.Test262.AnnexBarrier.emptyObject
#print axioms JsProof.Test262.AnnexBarrier.array
#print axioms JsProof.Test262.AnnexBarrier.Enumerates
#print axioms JsProof.Test262.AnnexBarrier.enumerates
#print axioms JsProof.Test262.AnnexBarrier.Pulls
#print axioms JsProof.Test262.AnnexBarrier.pulls
#print axioms JsProof.Test262.AnnexBarrier.catch_missing
#print axioms JsProof.Test262.AnnexBarrier.Control
#print axioms JsProof.Test262.AnnexBarrier.Surrounds
#print axioms JsProof.Test262.AnnexBarrier.Scope.control
#print axioms JsProof.Test262.AnnexBarrier.surrounds
#print axioms JsProof.Test262.AnnexBarrier.Surrounds.unique
#print axioms JsProof.Test262.AnnexBarrier.Cell
#print axioms JsProof.Test262.AnnexBarrier.Cell.read
#print axioms JsProof.Test262.AnnexBarrier.fresh
#print axioms JsProof.Test262.AnnexBarrier.distinct
#print axioms JsProof.Test262.AnnexBarrier.Cell.created
#print axioms JsProof.Test262.AnnexBarrier.Cell.other
#print axioms JsProof.Test262.AnnexBarrier.Cell.stable
#print axioms JsProof.Test262.AnnexBarrier.Cell.initialized
#print axioms JsProof.Test262.AnnexBarrier.prepared
#print axioms JsProof.Test262.AnnexBarrier.Cell.alternate
#print axioms JsProof.Test262.AnnexBarrier.Cell.published
#print axioms JsProof.Test262.AnnexBarrier.Missing
#print axioms JsProof.Test262.AnnexBarrier.absent
#print axioms JsProof.Test262.AnnexBarrier.absent_iff
#print axioms JsProof.Test262.AnnexBarrier.Missing.no_value
#print axioms JsProof.Test262.AnnexBarrier.Operation
#print axioms JsProof.Test262.AnnexBarrier.Resolution
#print axioms JsProof.Test262.AnnexBarrier.Resolves
#print axioms JsProof.Test262.AnnexBarrier.Resolves.unique
#print axioms JsProof.Test262.AnnexBarrier.Assertion
#print axioms JsProof.Test262.AnnexBarrier.inspect
#print axioms JsProof.Test262.AnnexBarrier.Holds
#print axioms JsProof.Test262.AnnexBarrier.inspect_iff
#print axioms JsProof.Test262.AnnexBarrier.observe
#print axioms JsProof.Test262.AnnexBarrier.Observes
#print axioms JsProof.Test262.AnnexBarrier.observe_iff
#print axioms JsProof.Test262.AnnexBarrier.Observes.frame
#print axioms JsProof.Test262.AnnexBarrier.Plan
#print axioms JsProof.Test262.AnnexBarrier.Plan.before
#print axioms JsProof.Test262.AnnexBarrier.Plan.after
#print axioms JsProof.Test262.AnnexBarrier.Plan.count
#print axioms JsProof.Test262.AnnexBarrier.Program
#print axioms JsProof.Test262.AnnexBarrier.run
#print axioms JsProof.Test262.AnnexBarrier.Run
#print axioms JsProof.Test262.AnnexBarrier.Runs
#print axioms JsProof.Test262.AnnexBarrier.run_iff
#print axioms JsProof.Test262.AnnexBarrier.Run.count
#print axioms JsProof.Test262.AnnexBarrier.Observes.kept
#print axioms JsProof.Test262.AnnexBarrier.Run.initial
#print axioms JsProof.Test262.AnnexBarrier.Run.alternate
#print axioms JsProof.Test262.AnnexBarrier.Run.hidden
#print axioms JsProof.Test262.AnnexBarrier.Run.exposed
#print axioms JsProof.Test262.AnnexBarrier.Runs.unique
#print axioms JsProof.Test262.AnnexBarrier.lex
#print axioms JsProof.Test262.AnnexBarrier.Parser.opening
#print axioms JsProof.Test262.AnnexBarrier.Parser.close
#print axioms JsProof.Test262.AnnexBarrier.Parser.same
#print axioms JsProof.Test262.AnnexBarrier.Parser.endProbe
#print axioms JsProof.Test262.AnnexBarrier.Parser.typed
#print axioms JsProof.Test262.AnnexBarrier.Parser.missing
#print axioms JsProof.Test262.AnnexBarrier.Parser.before
#print axioms JsProof.Test262.AnnexBarrier.Parser.after
#print axioms JsProof.Test262.AnnexBarrier.Parser.loop
#print axioms JsProof.Test262.AnnexBarrier.Parser.catching
#print axioms JsProof.Test262.AnnexBarrier.Parser.context
#print axioms JsProof.Test262.AnnexBarrier.Parser.finish
#print axioms JsProof.Test262.AnnexBarrier.parse
#print axioms JsProof.Test262.AnnexBarrier.check
#print axioms JsProof.Test262.AnnexBarrier.check_iff
#print axioms JsProof.Test262.AnnexBarrier.Run.classified
#print axioms JsProof.Test262.AnnexBarrier.Run.result
#print axioms JsProof.Test262.AnnexBarrier.Pass
#print axioms JsProof.Test262.AnnexBarrier.pass_sloppy
#print axioms JsProof.Test262.AnnexBarrier.replay
#print axioms JsProof.Test262.AnnexBarrier.no_strict
#print axioms JsProof.Test262.AnnexBarrier.Pass.observes
#print axioms JsProof.Test262.AnnexBarrier.Tests.block
#print axioms JsProof.Test262.AnnexBarrier.Tests.counted
#print axioms JsProof.Test262.AnnexBarrier.Tests.keys
#print axioms JsProof.Test262.AnnexBarrier.Tests.values
#print axioms JsProof.Test262.AnnexBarrier.Tests.switched
#print axioms JsProof.Test262.AnnexBarrier.Tests.catchKey
#print axioms JsProof.Test262.AnnexBarrier.Tests.caught
#print axioms JsProof.Test262.AnnexBarrier.Tests.alternate
#print axioms JsProof.Test262.AnnexBarrier.Tests.parameter
#print axioms JsProof.Test262.AnnexBarrier.Tests.unrelated
#print axioms JsProof.Test262.AnnexBarrier.Tests.wrongPattern
#print axioms JsProof.Test262.AnnexBarrier.Tests.wrongCatch
#print axioms JsProof.Test262.AnnexBarrier.Tests.wrongReturn
#print axioms JsProof.Test262.AnnexBarrier.Tests.throwLine
#print axioms JsProof.Test262.AnnexBarrier.Tests.returnLine
#print axioms JsProof.Test262.AnnexBarrier.Tests.noBreak
#print axioms JsProof.Test262.AnnexBarrier.Tests.inactive
#print axioms JsProof.Test262.AnnexBarrier.Tests.wrongName
#print axioms JsProof.Test262.AnnexBarrier.Tests.suffix
#print axioms JsProof.Test262.AnnexBarrier.Tests.extra
#print axioms JsProof.Test262.AnnexBarrier.Tests.missingEnd
