import Test262BranchSyntax
import Test262BranchSyntaxEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 38000
set_option maxHeartbeats 5000000

namespace JsProof.Test262.BranchSyntax.Tests

def accepts (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false

def acceptsEval (src : String) : Bool :=
  match BranchSyntaxEval.lex src with
  | .ok ts => match BranchSyntaxEval.parse ts with
    | some p => BranchSyntaxEval.check p
    | none => false
  | .error _ => false

def synthetic (input : String) :=
  "var cond1Count=0;var cond2Count=0;var cond1=function(){cond1Count+=1;return {};};"
  ++ "var cond2=function(){cond2Count+=1;};for(" ++ input
  ++ ";false;);assert.sameValue(cond1Count,0);assert.sameValue(cond2Count,1);"

def inside (input : String) :=
  "if((eval('" ++ input ++ "'))!==true){throw new Test262Error('miss');}"

theorem swapped : accepts (synthetic "false ? '' in cond1() : cond2()") = true := by kernel_rfl

theorem decoded :
    acceptsEval (inside "true\\uFEFF?\\u205Ftrue\\u2028:\\u000Afalse") = true := by kernel_rfl

theorem false_arm_in :
    accepts (synthetic "false ? cond1() : '' in cond2()") = false := by kernel_rfl
theorem wrong_counts :
    accepts (synthetic "true ? '' in cond1() : cond2()") = false := by kernel_rfl
theorem injected_statement :
    acceptsEval (inside "true?true:false;true") = false := by kernel_rfl
theorem nonseparator :
    acceptsEval (inside "false?false\\u0085:true") = false := by kernel_rfl
theorem old_separator :
    acceptsEval (inside "false?false\\u180E:true") = false := by kernel_rfl
theorem split_keyword :
    acceptsEval (inside "fa\\u0020lse?false:true") = false := by kernel_rfl
theorem wrong_value :
    acceptsEval (inside "false?true:false") = false := by kernel_rfl
theorem all_probes :
    acceptsEval (inside "true?true:false" ++ inside "true?false:true") = false := by kernel_rfl
theorem empty : acceptsEval "" = false := by kernel_rfl


end JsProof.Test262.BranchSyntax.Tests

#print axioms JsProof.Test262.BranchSyntax.counter
#print axioms JsProof.Test262.BranchSyntax.callee
#print axioms JsProof.Test262.BranchSyntax.closure
#print axioms JsProof.Test262.BranchSyntax.base
#print axioms JsProof.Test262.BranchSyntax.initial
#print axioms JsProof.Test262.BranchSyntax.functionId
#print axioms JsProof.Test262.BranchSyntax.increment
#print axioms JsProof.Test262.BranchSyntax.updated
#print axioms JsProof.Test262.BranchSyntax.assigned
#print axioms JsProof.Test262.BranchSyntax.installed
#print axioms JsProof.Test262.BranchSyntax.invoke
#print axioms JsProof.Test262.BranchSyntax.Atom
#print axioms JsProof.Test262.BranchSyntax.read
#print axioms JsProof.Test262.BranchSyntax.initializer
#print axioms JsProof.Test262.BranchSyntax.objectResult
#print axioms JsProof.Test262.BranchSyntax.finalHeap
#print axioms JsProof.Test262.BranchSyntax.answer
#print axioms JsProof.Test262.BranchSyntax.lookup_empty
#print axioms JsProof.Test262.BranchSyntax.called
#print axioms JsProof.Test262.BranchSyntax.selected
#print axioms JsProof.Test262.BranchSyntax.counts
#print axioms JsProof.Test262.BranchSyntax.Program
#print axioms JsProof.Test262.BranchSyntax.loop
#print axioms JsProof.Test262.BranchSyntax.stop
#print axioms JsProof.Test262.BranchSyntax.check
#print axioms JsProof.Test262.BranchSyntax.Effects
#print axioms JsProof.Test262.BranchSyntax.check_iff
#print axioms JsProof.Test262.BranchSyntax.lex
#print axioms JsProof.Test262.BranchSyntax.Read.count
#print axioms JsProof.Test262.BranchSyntax.Read.head
#print axioms JsProof.Test262.BranchSyntax.Read.expected
#print axioms JsProof.Test262.BranchSyntax.Read.script
#print axioms JsProof.Test262.BranchSyntax.parse
#print axioms JsProof.Test262.BranchSyntax.parse_iff
#print axioms JsProof.Test262.BranchSyntax.Pass
#print axioms JsProof.Test262.BranchSyntax.pass_both
#print axioms JsProof.Test262.BranchSyntax.replay
#print axioms JsProof.Test262.BranchSyntax.Pass.effects
#print axioms JsProof.Test262.BranchSyntaxEval.space
#print axioms JsProof.Test262.BranchSyntaxEval.skip
#print axioms JsProof.Test262.BranchSyntaxEval.skip_gap
#print axioms JsProof.Test262.BranchSyntaxEval.boolWord
#print axioms JsProof.Test262.BranchSyntaxEval.word
#print axioms JsProof.Test262.BranchSyntaxEval.bool_gap
#print axioms JsProof.Test262.BranchSyntaxEval.Term
#print axioms JsProof.Test262.BranchSyntaxEval.Term.reply
#print axioms JsProof.Test262.BranchSyntaxEval.Term.expression
#print axioms JsProof.Test262.BranchSyntaxEval.decode
#print axioms JsProof.Test262.BranchSyntaxEval.source
#print axioms JsProof.Test262.BranchSyntaxEval.read_gaps
#print axioms JsProof.Test262.BranchSyntaxEval.parseText
#print axioms JsProof.Test262.BranchSyntaxEval.interpret
#print axioms JsProof.Test262.BranchSyntaxEval.engine
#print axioms JsProof.Test262.BranchSyntaxEval.evaluated
#print axioms JsProof.Test262.BranchSyntaxEval.no_gate
#print axioms JsProof.Test262.BranchSyntaxEval.complete
#print axioms JsProof.Test262.BranchSyntaxEval.any_gaps
#print axioms JsProof.Test262.BranchSyntaxEval.Probe
#print axioms JsProof.Test262.BranchSyntaxEval.Program
#print axioms JsProof.Test262.BranchSyntaxEval.Program.all
#print axioms JsProof.Test262.BranchSyntaxEval.accepted
#print axioms JsProof.Test262.BranchSyntaxEval.Verified
#print axioms JsProof.Test262.BranchSyntaxEval.accepted_iff
#print axioms JsProof.Test262.BranchSyntaxEval.check
#print axioms JsProof.Test262.BranchSyntaxEval.Effects
#print axioms JsProof.Test262.BranchSyntaxEval.check_iff
#print axioms JsProof.Test262.BranchSyntaxEval.Effects.first
#print axioms JsProof.Test262.BranchSyntaxEval.lex
#print axioms JsProof.Test262.BranchSyntaxEval.Read.probe
#print axioms JsProof.Test262.BranchSyntaxEval.Read.more
#print axioms JsProof.Test262.BranchSyntaxEval.Read.script
#print axioms JsProof.Test262.BranchSyntaxEval.parse
#print axioms JsProof.Test262.BranchSyntaxEval.parse_iff
#print axioms JsProof.Test262.BranchSyntaxEval.Pass
#print axioms JsProof.Test262.BranchSyntaxEval.pass_both
#print axioms JsProof.Test262.BranchSyntaxEval.replay
#print axioms JsProof.Test262.BranchSyntaxEval.Pass.effects
#print axioms JsProof.Test262.BranchSyntax.Tests.swapped
#print axioms JsProof.Test262.BranchSyntax.Tests.decoded
#print axioms JsProof.Test262.BranchSyntax.Tests.false_arm_in
#print axioms JsProof.Test262.BranchSyntax.Tests.wrong_counts
#print axioms JsProof.Test262.BranchSyntax.Tests.injected_statement
#print axioms JsProof.Test262.BranchSyntax.Tests.nonseparator
#print axioms JsProof.Test262.BranchSyntax.Tests.old_separator
#print axioms JsProof.Test262.BranchSyntax.Tests.split_keyword
#print axioms JsProof.Test262.BranchSyntax.Tests.wrong_value
#print axioms JsProof.Test262.BranchSyntax.Tests.all_probes
#print axioms JsProof.Test262.BranchSyntax.Tests.empty
