import Test262AccessorBuiltin
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AccessorBuiltin.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def probe (expr expected : String) :=
  "if(" ++ expr ++ "!==" ++ expected ++ "){throw new Test262Error('x'+(" ++ expr ++ "));}"

theorem number_pair : test (probe "1..toString()" "'1'" ++
    probe "1.1.toFixed(5)" "'1.10000'") = true := by kernel_rfl

theorem text_pair : test (probe "new String('abc123').charAt(2)" "'c'" ++
    probe "'abc123'['length']" "6") = true := by kernel_rfl

theorem adjacency : test (probe "1.toString()" "'1'") = false := by kernel_rfl

theorem extra : test (probe "1.['toFixed'](5)" "'1.00000'") = true := by kernel_rfl
theorem wrong_rounding : test (probe "1.1.toFixed(5)" "'1.10001'") = false := by kernel_rfl
theorem boolean_pair : test (probe "true.toString()" "'true'" ++
    probe "new Boolean(false)['toString']()" "'false'") = true := by kernel_rfl
theorem brand : test (probe "new String(true).toString()" "'true'") = false := by kernel_rfl
theorem unknown : test (probe "true['toFixed'](5)" "'x'") = false := by kernel_rfl
theorem wrong_arg : test (probe "1..toFixed(2)" "'1.00'") = false := by kernel_rfl
theorem tail : test (probe "1..toString()" "'1'" ++ "null;") = false := by kernel_rfl

def attempt (expr err : String) :=
  "try{" ++ expr ++ ";throw new Test262Error('a'+(" ++ expr ++ "));}" ++
  "catch(e){if((e instanceof " ++ err ++ ")!==true){throw new Test262Error('b'+(e));}}"

theorem catches : test (attempt "null.toString()" "TypeError" ++
    attempt "null['toString']()" "TypeError") = true := by kernel_rfl
theorem mismatch : test (attempt "undefined.toString()" "ReferenceError" ++
    attempt "undefined['toString']()" "ReferenceError") = false := by kernel_rfl


end JsProof.Test262.AccessorBuiltin.Tests

#print axioms JsProof.Test262.AccessorBuiltin.fractional
#print axioms JsProof.Test262.AccessorBuiltin.literal
#print axioms JsProof.Test262.AccessorBuiltin.rounded
#print axioms JsProof.Test262.AccessorBuiltin.argument
#print axioms JsProof.Test262.AccessorBuiltin.method
#print axioms JsProof.Test262.AccessorBuiltin.digits
#print axioms JsProof.Test262.AccessorBuiltin.exact_digits
#print axioms JsProof.Test262.AccessorBuiltin.one
#print axioms JsProof.Test262.AccessorBuiltin.one_fixed
#print axioms JsProof.Test262.AccessorBuiltin.fractional_fixed
#print axioms JsProof.Test262.AccessorBuiltin.format
#print axioms JsProof.Test262.AccessorBuiltin.formatted
#print axioms JsProof.Test262.AccessorBuiltin.Operation
#print axioms JsProof.Test262.AccessorBuiltin.Reply
#print axioms JsProof.Test262.AccessorBuiltin.boolId
#print axioms JsProof.Test262.AccessorBuiltin.numberId
#print axioms JsProof.Test262.AccessorBuiltin.fixedId
#print axioms JsProof.Test262.AccessorBuiltin.stringId
#print axioms JsProof.Test262.AccessorBuiltin.charId
#print axioms JsProof.Test262.AccessorBuiltin.errorCtor
#print axioms JsProof.Test262.AccessorBuiltin.errorProto
#print axioms JsProof.Test262.AccessorBuiltin.methodAt
#print axioms JsProof.Test262.AccessorBuiltin.realm
#print axioms JsProof.Test262.AccessorBuiltin.raw
#print axioms JsProof.Test262.AccessorBuiltin.read
#print axioms JsProof.Test262.AccessorBuiltin.stringBody
#print axioms JsProof.Test262.AccessorBuiltin.strings
#print axioms JsProof.Test262.AccessorBuiltin.character
#print axioms JsProof.Test262.AccessorBuiltin.charAt
#print axioms JsProof.Test262.AccessorBuiltin.call
#print axioms JsProof.Test262.AccessorBuiltin.ops
#print axioms JsProof.Test262.AccessorBuiltin.accessed
#print axioms JsProof.Test262.AccessorBuiltin.supplied
#print axioms JsProof.Test262.AccessorBuiltin.string_conversions
#print axioms JsProof.Test262.AccessorBuiltin.Input
#print axioms JsProof.Test262.AccessorBuiltin.Input.value
#print axioms JsProof.Test262.AccessorBuiltin.Input.brand
#print axioms JsProof.Test262.AccessorBuiltin.OperationName
#print axioms JsProof.Test262.AccessorBuiltin.OperationName.name
#print axioms JsProof.Test262.AccessorBuiltin.OperationName.args
#print axioms JsProof.Test262.AccessorBuiltin.Probe
#print axioms JsProof.Test262.AccessorBuiltin.Probe.key
#print axioms JsProof.Test262.AccessorBuiltin.bracket_key
#print axioms JsProof.Test262.AccessorBuiltin.available
#print axioms JsProof.Test262.AccessorBuiltin.receive
#print axioms JsProof.Test262.AccessorBuiltin.Received
#print axioms JsProof.Test262.AccessorBuiltin.receive_iff
#print axioms JsProof.Test262.AccessorBuiltin.getOrCall
#print axioms JsProof.Test262.AccessorBuiltin.Performed
#print axioms JsProof.Test262.AccessorBuiltin.operation_iff
#print axioms JsProof.Test262.AccessorBuiltin.step
#print axioms JsProof.Test262.AccessorBuiltin.Step
#print axioms JsProof.Test262.AccessorBuiltin.step_iff
#print axioms JsProof.Test262.AccessorBuiltin.steps
#print axioms JsProof.Test262.AccessorBuiltin.Steps
#print axioms JsProof.Test262.AccessorBuiltin.steps_iff
#print axioms JsProof.Test262.AccessorBuiltin.Steps.unique
#print axioms JsProof.Test262.AccessorBuiltin.NilBase
#print axioms JsProof.Test262.AccessorBuiltin.NilBase.value
#print axioms JsProof.Test262.AccessorBuiltin.NilBase.read
#print axioms JsProof.Test262.AccessorBuiltin.nameKey
#print axioms JsProof.Test262.AccessorBuiltin.failure
#print axioms JsProof.Test262.AccessorBuiltin.handler
#print axioms JsProof.Test262.AccessorBuiltin.attempt
#print axioms JsProof.Test262.AccessorBuiltin.interrupted
#print axioms JsProof.Test262.AccessorBuiltin.once
#print axioms JsProof.Test262.AccessorBuiltin.twice
#print axioms JsProof.Test262.AccessorBuiltin.caught
#print axioms JsProof.Test262.AccessorBuiltin.Program
#print axioms JsProof.Test262.AccessorBuiltin.run
#print axioms JsProof.Test262.AccessorBuiltin.Runs
#print axioms JsProof.Test262.AccessorBuiltin.run_iff
#print axioms JsProof.Test262.AccessorBuiltin.Tokens
#print axioms JsProof.Test262.AccessorBuiltin.readPart
#print axioms JsProof.Test262.AccessorBuiltin.lex
#print axioms JsProof.Test262.AccessorBuiltin.Read.literal
#print axioms JsProof.Test262.AccessorBuiltin.Read.base
#print axioms JsProof.Test262.AccessorBuiltin.Read.member
#print axioms JsProof.Test262.AccessorBuiltin.Read.action
#print axioms JsProof.Test262.AccessorBuiltin.Read.expression
#print axioms JsProof.Test262.AccessorBuiltin.Read.expected
#print axioms JsProof.Test262.AccessorBuiltin.Read.failing
#print axioms JsProof.Test262.AccessorBuiltin.Read.probe
#print axioms JsProof.Test262.AccessorBuiltin.Read.rest
#print axioms JsProof.Test262.AccessorBuiltin.Read.ordinary
#print axioms JsProof.Test262.AccessorBuiltin.Read.access
#print axioms JsProof.Test262.AccessorBuiltin.Read.attempt
#print axioms JsProof.Test262.AccessorBuiltin.Read.caught
#print axioms JsProof.Test262.AccessorBuiltin.Read.script
#print axioms JsProof.Test262.AccessorBuiltin.parse
#print axioms JsProof.Test262.AccessorBuiltin.parse_iff
#print axioms JsProof.Test262.AccessorBuiltin.check
#print axioms JsProof.Test262.AccessorBuiltin.check_iff
#print axioms JsProof.Test262.AccessorBuiltin.Pass
#print axioms JsProof.Test262.AccessorBuiltin.pass_both
#print axioms JsProof.Test262.AccessorBuiltin.replay
#print axioms JsProof.Test262.AccessorBuiltin.Tests.number_pair
#print axioms JsProof.Test262.AccessorBuiltin.Tests.text_pair
#print axioms JsProof.Test262.AccessorBuiltin.Tests.adjacency
#print axioms JsProof.Test262.AccessorBuiltin.Tests.extra
#print axioms JsProof.Test262.AccessorBuiltin.Tests.wrong_rounding
#print axioms JsProof.Test262.AccessorBuiltin.Tests.boolean_pair
#print axioms JsProof.Test262.AccessorBuiltin.Tests.brand
#print axioms JsProof.Test262.AccessorBuiltin.Tests.unknown
#print axioms JsProof.Test262.AccessorBuiltin.Tests.wrong_arg
#print axioms JsProof.Test262.AccessorBuiltin.Tests.tail
#print axioms JsProof.Test262.AccessorBuiltin.Tests.catches
#print axioms JsProof.Test262.AccessorBuiltin.Tests.mismatch
