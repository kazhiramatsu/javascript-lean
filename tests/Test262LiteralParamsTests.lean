import Test262LiteralParams
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.LiteralParams.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def entrySource (star evalText next want : String) :=
  "var x='A';var probeParam,probeBody;({" ++ star ++
  "m(...[_=(eval('" ++ evalText ++ "'),probeParam=function(){return x;})]){" ++
  "probeBody=function(){return x;};}}.m()" ++ next ++ ");" ++
  "assert.sameValue(probeParam(),'B');assert.sameValue(probeBody(),'" ++ want ++ "');"

theorem method_ok : test (entrySource "" "var x=\"B\";" "" "B") = true := by kernel_rfl
theorem generator_ok : test (entrySource "*" "var x=\"B\";" ".next()" "B") = true := by kernel_rfl
theorem missing_next : test (entrySource "*" "var x=\"B\";" "" "B") = false := by kernel_rfl

theorem wrong_binding : test (entrySource "" "var y=\"B\";" "" "B") = false := by kernel_rfl
theorem outer_not_seen : test (entrySource "*" "var x=\"B\";" ".next()" "A") = false := by kernel_rfl
theorem unsupported_tail : test (entrySource "" "var x=\"B\"; f();" "" "B") = false := by kernel_rfl
theorem changing_scope : test ("var x='A';var probe1,probe2;({m(_=probe1=function(){return x;}," ++
    "...[__=(eval('var x=\"B\";'),probe2=function(){return x;})]){}}.m());" ++
    "assert.sameValue(probe1(),'B');assert.sameValue(probe2(),'B');") = true := by kernel_rfl


end JsProof.Test262.LiteralParams.Tests

#print axioms JsProof.Test262.LiteralParams.target
#print axioms JsProof.Test262.LiteralParams.expected
#print axioms JsProof.Test262.LiteralParams.entry
#print axioms JsProof.Test262.LiteralParams.collect
#print axioms JsProof.Test262.LiteralParams.method_arguments
#print axioms JsProof.Test262.LiteralParams.methodAttempt
#print axioms JsProof.Test262.LiteralParams.transfer
#print axioms JsProof.Test262.LiteralParams.composed
#print axioms JsProof.Test262.LiteralParams.deferred
#print axioms JsProof.Test262.LiteralParams.before_next
#print axioms JsProof.Test262.LiteralParams.before_and_after
#print axioms JsProof.Test262.LiteralParams.drive
#print axioms JsProof.Test262.LiteralParams.drive_iff
#print axioms JsProof.Test262.LiteralParams.lex
#print axioms JsProof.Test262.LiteralParams.Program
#print axioms JsProof.Test262.LiteralParams.read
#print axioms JsProof.Test262.LiteralParams.parse
#print axioms JsProof.Test262.LiteralParams.project
#print axioms JsProof.Test262.LiteralParams.check
#print axioms JsProof.Test262.LiteralParams.Observed
#print axioms JsProof.Test262.LiteralParams.check_iff
#print axioms JsProof.Test262.LiteralParams.retained
#print axioms JsProof.Test262.LiteralParams.Pass
#print axioms JsProof.Test262.LiteralParams.pass_sloppy
#print axioms JsProof.Test262.LiteralParams.replay
#print axioms JsProof.Test262.LiteralParams.sloppy_only
#print axioms JsProof.Test262.LiteralParams.Tests.method_ok
#print axioms JsProof.Test262.LiteralParams.Tests.generator_ok
#print axioms JsProof.Test262.LiteralParams.Tests.missing_next
#print axioms JsProof.Test262.LiteralParams.Tests.wrong_binding
#print axioms JsProof.Test262.LiteralParams.Tests.outer_not_seen
#print axioms JsProof.Test262.LiteralParams.Tests.unsupported_tail
#print axioms JsProof.Test262.LiteralParams.Tests.changing_scope
