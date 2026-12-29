import Test262CallActual
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallActual.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def header := "var f_arg=function(x,y){return arguments;}\n"
def assertion (term value : String) := "if(" ++ term ++ "!==" ++ value ++
  "){throw new Test262Error('missing'+(" ++ term ++ "));}"

theorem arity : test (header ++ assertion "f_arg(9).length" "1" ++ assertion "f_arg.length" "2") = true :=
  by kernel_rfl
theorem extra : test ("function f_arg(){return arguments;}" ++ assertion "f_arg(2,9)[1]" "9") = true :=
  by kernel_rfl
theorem absent : test (header ++ assertion "f_arg(1)[1]" "undefined") = true := by kernel_rfl

theorem distinct : test (header ++ assertion "f_arg().length" "2") = false := by kernel_rfl
theorem wrong : test (header ++ assertion "f_arg(1,2,3)[2]" "2") = false := by kernel_rfl
theorem interrupted : test ("function f_arg(){return\narguments;}" ++ assertion "f_arg().length" "0") = false :=
  by kernel_rfl
theorem changed : test ("function f_arg(){return [1];}" ++ assertion "f_arg()[0]" "1") = false :=
  by kernel_rfl
theorem extraStatement : test (header ++ assertion "f_arg()[0]" "undefined" ++ "f_arg();") = false :=
  by kernel_rfl
theorem empty : test header = false := by kernel_rfl
theorem noSeparator : test ("var f_arg=function(){return arguments;}" ++ assertion "f_arg.length" "0") = false :=
  by kernel_rfl

end JsProof.Test262.CallActual.Tests

#print axioms JsProof.Test262.CallActual.V
#print axioms JsProof.Test262.CallActual.Tokens
#print axioms JsProof.Test262.CallActual.lex
#print axioms JsProof.Test262.CallActual.Source
#print axioms JsProof.Test262.CallActual.Probe
#print axioms JsProof.Test262.CallActual.Program
#print axioms JsProof.Test262.CallActual.Program.arity
#print axioms JsProof.Test262.CallActual.Read.source
#print axioms JsProof.Test262.CallActual.Read.expected
#print axioms JsProof.Test262.CallActual.Read.probe
#print axioms JsProof.Test262.CallActual.Read.probes
#print axioms JsProof.Test262.CallActual.Read.separator
#print axioms JsProof.Test262.CallActual.parse
#print axioms JsProof.Test262.CallActual.Frame
#print axioms JsProof.Test262.CallActual.Frame.argument
#print axioms JsProof.Test262.CallActual.Frame.linked
#print axioms JsProof.Test262.CallActual.Frame.parameter
#print axioms JsProof.Test262.CallActual.Frame.object
#print axioms JsProof.Test262.CallActual.lengthDescriptor
#print axioms JsProof.Test262.CallActual.mapped
#print axioms JsProof.Test262.CallActual.strictSnapshot
#print axioms JsProof.Test262.CallActual.missingLink
#print axioms JsProof.Test262.CallActual.Store
#print axioms JsProof.Test262.CallActual.lengthRead
#print axioms JsProof.Test262.CallActual.indexedRead
#print axioms JsProof.Test262.CallActual.functionId
#print axioms JsProof.Test262.CallActual.start
#print axioms JsProof.Test262.CallActual.declared
#print axioms JsProof.Test262.CallActual.enter
#print axioms JsProof.Test262.CallActual.entered
#print axioms JsProof.Test262.CallActual.value
#print axioms JsProof.Test262.CallActual.values
#print axioms JsProof.Test262.CallActual.arguments
#print axioms JsProof.Test262.CallActual.operations
#print axioms JsProof.Test262.CallActual.functionRef
#print axioms JsProof.Test262.CallActual.invoke
#print axioms JsProof.Test262.CallActual.called
#print axioms JsProof.Test262.CallActual.blocked
#print axioms JsProof.Test262.CallActual.read
#print axioms JsProof.Test262.CallActual.read_iff
#print axioms JsProof.Test262.CallActual.field
#print axioms JsProof.Test262.CallActual.observe
#print axioms JsProof.Test262.CallActual.observed
#print axioms JsProof.Test262.CallActual.expected
#print axioms JsProof.Test262.CallActual.step
#print axioms JsProof.Test262.CallActual.Step
#print axioms JsProof.Test262.CallActual.step_iff
#print axioms JsProof.Test262.CallActual.run
#print axioms JsProof.Test262.CallActual.Runs
#print axioms JsProof.Test262.CallActual.run_iff
#print axioms JsProof.Test262.CallActual.each
#print axioms JsProof.Test262.CallActual.succeeds
#print axioms JsProof.Test262.CallActual.check
#print axioms JsProof.Test262.CallActual.Effects
#print axioms JsProof.Test262.CallActual.succeeds_iff
#print axioms JsProof.Test262.CallActual.check_iff
#print axioms JsProof.Test262.CallActual.Pass
#print axioms JsProof.Test262.CallActual.pass_both
#print axioms JsProof.Test262.CallActual.replay
#print axioms JsProof.Test262.CallActual.Tests.arity
#print axioms JsProof.Test262.CallActual.Tests.extra
#print axioms JsProof.Test262.CallActual.Tests.absent
#print axioms JsProof.Test262.CallActual.Tests.distinct
#print axioms JsProof.Test262.CallActual.Tests.wrong
#print axioms JsProof.Test262.CallActual.Tests.interrupted
#print axioms JsProof.Test262.CallActual.Tests.changed
#print axioms JsProof.Test262.CallActual.Tests.extraStatement
#print axioms JsProof.Test262.CallActual.Tests.empty
#print axioms JsProof.Test262.CallActual.Tests.noSeparator
