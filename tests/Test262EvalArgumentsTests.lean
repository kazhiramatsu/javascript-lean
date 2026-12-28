import Test262EvalArguments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EvalArguments.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


open GeneratorMeta (ascii)
def setup := "var nextCount=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){var i=nextCount++;"
def item := "if(i<elements.length){return {done:false,value:elements[i]};}"
def last := "return {done:true,value:undefined};}};};"
def shell (inputs : String) := "var x='a';(function(){var x='b';eval(" ++ inputs ++ ");assert.sameValue(x,7);})();assert.sameValue(x,'a');"
def endCount (n : String) := "assert.sameValue(nextCount," ++ n ++ ");"
def two := "var elements=['x=7;', 'throw 42;',];" ++ setup ++ item ++ last ++ shell "...iter" ++ endCount "3"
def first := "var x;eval('x=6','this is not code');if(x!==6){throw new Test262Error('bad'+(x));}"
def naught := "var result=eval(...iter);assert.sameValue(result,undefined);"

theorem laterNotParsed : test first = true := by kernel_rfl
theorem allConsumed : test two = true := by kernel_rfl
theorem emptyNext : test (setup ++ last ++ naught ++ endCount "0") = false := by kernel_rfl
theorem notCalled : test "assert.throws(ReferenceError,function(){eval(unresolvable);});" = true := by kernel_rfl
theorem emptyCall : test "assert.sameValue(eval(),undefined);" = true := by kernel_rfl
theorem startSpread : test (setup ++ last ++ shell "...iter,'x=7'" ++ endCount "1") = true := by kernel_rfl
theorem endSpread : test (setup ++ last ++ shell "'x=7',...iter" ++ endCount "1") = true := by kernel_rfl
theorem rejectSuffix : test (first ++ "x;") = false := by kernel_rfl
theorem splitDots : test (setup ++ last ++ shell ". . .iter,'x=7'" ++ endCount "1") = false := by kernel_rfl
theorem extraInner : check (.first (ascii "x=1;x=2;") [] 1) = false := by kernel_rfl
theorem state : check (.scope (.leading (ascii "x=1")) [65] [66] 1 [66] 1) = false := by kernel_rfl
theorem count : check (.scope (.pair (ascii "x=3") (ascii "x=4")) [] [] 3 [] 2) = false := by kernel_rfl
theorem late : check (.scope (.pair (ascii "x=3") (ascii "x=4")) [] [] 4 [] 3) = false := by kernel_rfl
theorem gap : test ("var nextCount=0;var iter={};iter[Symbol.iterator]=function(){return {next:function(){var i=nextCount\n++;" ++ last ++ naught ++ endCount "1") = false := by kernel_rfl


end JsProof.Test262.EvalArguments.Tests

#print axioms JsProof.Test262.EvalArguments.text
#print axioms JsProof.Test262.EvalArguments.Cursor
#print axioms JsProof.Test262.EvalArguments.advance
#print axioms JsProof.Test262.EvalArguments.ResultOf
#print axioms JsProof.Test262.EvalArguments.cursorOps
#print axioms JsProof.Test262.EvalArguments.endAt
#print axioms JsProof.Test262.EvalArguments.iterator
#print axioms JsProof.Test262.EvalArguments.walked
#print axioms JsProof.Test262.EvalArguments.expanded
#print axioms JsProof.Test262.EvalArguments.full
#print axioms JsProof.Test262.EvalArguments.exact_counts
#print axioms JsProof.Test262.EvalArguments.Answer
#print axioms JsProof.Test262.EvalArguments.beginEval
#print axioms JsProof.Test262.EvalArguments.Entered
#print axioms JsProof.Test262.EvalArguments.beginEval_iff
#print axioms JsProof.Test262.EvalArguments.argumentsThrow
#print axioms JsProof.Test262.EvalArguments.firstOnly
#print axioms JsProof.Test262.EvalArguments.noValues
#print axioms JsProof.Test262.EvalArguments.Tokens
#print axioms JsProof.Test262.EvalArguments.Inputs
#print axioms JsProof.Test262.EvalArguments.Program
#print axioms JsProof.Test262.EvalArguments.scan
#print axioms JsProof.Test262.EvalArguments.lex
#print axioms JsProof.Test262.EvalArguments.Read.same
#print axioms JsProof.Test262.EvalArguments.Read.stop
#print axioms JsProof.Test262.EvalArguments.Read.argument
#print axioms JsProof.Test262.EvalArguments.Read.spread
#print axioms JsProof.Test262.EvalArguments.Read.immediate
#print axioms JsProof.Test262.EvalArguments.Read.elements
#print axioms JsProof.Test262.EvalArguments.Read.block
#print axioms JsProof.Test262.EvalArguments.Read.iterator
#print axioms JsProof.Test262.EvalArguments.Read.inputs
#print axioms JsProof.Test262.EvalArguments.Read.count
#print axioms JsProof.Test262.EvalArguments.Read.localCall
#print axioms JsProof.Test262.EvalArguments.parse
#print axioms JsProof.Test262.EvalArguments.Frame
#print axioms JsProof.Test262.EvalArguments.Store
#print axioms JsProof.Test262.EvalArguments.start
#print axioms JsProof.Test262.EvalArguments.scopedX
#print axioms JsProof.Test262.EvalArguments.update
#print axioms JsProof.Test262.EvalArguments.evaluate
#print axioms JsProof.Test262.EvalArguments.engine
#print axioms JsProof.Test262.EvalArguments.forgotten
#print axioms JsProof.Test262.EvalArguments.argument
#print axioms JsProof.Test262.EvalArguments.stepped
#print axioms JsProof.Test262.EvalArguments.spread
#print axioms JsProof.Test262.EvalArguments.spreadRuns
#print axioms JsProof.Test262.EvalArguments.Inputs.args
#print axioms JsProof.Test262.EvalArguments.Inputs.first
#print axioms JsProof.Test262.EvalArguments.Inputs.more
#print axioms JsProof.Test262.EvalArguments.Inputs.stream
#print axioms JsProof.Test262.EvalArguments.argumentOrder
#print axioms JsProof.Test262.EvalArguments.Program.env
#print axioms JsProof.Test262.EvalArguments.Program.args
#print axioms JsProof.Test262.EvalArguments.invoke
#print axioms JsProof.Test262.EvalArguments.updated
#print axioms JsProof.Test262.EvalArguments.completedWorld
#print axioms JsProof.Test262.EvalArguments.decoded
#print axioms JsProof.Test262.EvalArguments.innerSource
#print axioms JsProof.Test262.EvalArguments.localWrite
#print axioms JsProof.Test262.EvalArguments.localEffects
#print axioms JsProof.Test262.EvalArguments.leading_eq_trailing
#print axioms JsProof.Test262.EvalArguments.globalWrite
#print axioms JsProof.Test262.EvalArguments.firstStored
#print axioms JsProof.Test262.EvalArguments.exhausted
#print axioms JsProof.Test262.EvalArguments.missing
#print axioms JsProof.Test262.EvalArguments.omitted
#print axioms JsProof.Test262.EvalArguments.uncallable
#print axioms JsProof.Test262.EvalArguments.caught
#print axioms JsProof.Test262.EvalArguments.errorObserved
#print axioms JsProof.Test262.EvalArguments.readBack
#print axioms JsProof.Test262.EvalArguments.confirmed
#print axioms JsProof.Test262.EvalArguments.observe
#print axioms JsProof.Test262.EvalArguments.run
#print axioms JsProof.Test262.EvalArguments.Runs
#print axioms JsProof.Test262.EvalArguments.run_iff
#print axioms JsProof.Test262.EvalArguments.firstSource
#print axioms JsProof.Test262.EvalArguments.scopeVerified
#print axioms JsProof.Test262.EvalArguments.firstVerified
#print axioms JsProof.Test262.EvalArguments.exhaustedVerified
#print axioms JsProof.Test262.EvalArguments.errorVerified
#print axioms JsProof.Test262.EvalArguments.succeeds
#print axioms JsProof.Test262.EvalArguments.check
#print axioms JsProof.Test262.EvalArguments.Effects
#print axioms JsProof.Test262.EvalArguments.succeeds_iff
#print axioms JsProof.Test262.EvalArguments.check_iff
#print axioms JsProof.Test262.EvalArguments.Pass
#print axioms JsProof.Test262.EvalArguments.pass_both
#print axioms JsProof.Test262.EvalArguments.replay
#print axioms JsProof.Test262.EvalArguments.Tests.laterNotParsed
#print axioms JsProof.Test262.EvalArguments.Tests.allConsumed
#print axioms JsProof.Test262.EvalArguments.Tests.emptyNext
#print axioms JsProof.Test262.EvalArguments.Tests.notCalled
#print axioms JsProof.Test262.EvalArguments.Tests.emptyCall
#print axioms JsProof.Test262.EvalArguments.Tests.startSpread
#print axioms JsProof.Test262.EvalArguments.Tests.endSpread
#print axioms JsProof.Test262.EvalArguments.Tests.rejectSuffix
#print axioms JsProof.Test262.EvalArguments.Tests.splitDots
#print axioms JsProof.Test262.EvalArguments.Tests.extraInner
#print axioms JsProof.Test262.EvalArguments.Tests.state
#print axioms JsProof.Test262.EvalArguments.Tests.count
#print axioms JsProof.Test262.EvalArguments.Tests.late
#print axioms JsProof.Test262.EvalArguments.Tests.gap
