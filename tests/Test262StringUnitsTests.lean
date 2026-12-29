import Test262StringUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StringUnits.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def pair (a b : String) := "if(" ++ a ++ "!==" ++ b ++ "){throw new Test262Error('checked');}"
def loop (left right high : String) (suffix := "++") :=
  "var CharacterCode=[" ++ left ++ "];var NonEscapeCharacter=[" ++ right ++
  "];for(var index=0;index<=" ++ high ++ ";index" ++ suffix ++
  "){if(String.fromCharCode(CharacterCode[index])!==NonEscapeCharacter[index]){" ++
  "throw new Test262Error('#'+NonEscapeCharacter[index]+' ');}}"

theorem direct : test (pair "String.fromCharCode(0x0418)" "'\\И'") = true := by kernel_rfl
theorem decimal : test (pair "'\\x0c3'" "String.fromCharCode('12')+'3'") = true := by kernel_rfl
theorem high_surrogate : test (pair "'\\uD800'" "String.fromCharCode(0xD800)") = true := by kernel_rfl
theorem truncated : test (pair "String.fromCharCode('65537')" "'\\x01'") = true := by kernel_rfl
theorem bounded_loop : test (loop "0x42,0x043A" "'\\B','\\к'" "1") = true := by kernel_rfl
theorem words : test ("var unicode=['\\u{1F610}','\\x4A'];var character=['😐','J'];" ++
    "for(var index=0;index<=1;index++){if(unicode[index]!==character[index]){" ++
    "throw new Test262Error('#'+character[index]+' ');}}") = true := by kernel_rfl
theorem short_loop : test (loop "0x42,0x043A" "'\\B','\\к'" "0") = false := by kernel_rfl
theorem long_loop : test (loop "0x42" "'\\B'" "1") = false := by kernel_rfl
theorem changed : test (loop "0x42,0x043A" "'\\B','\\К'" "1") = false := by kernel_rfl
theorem gap : test (loop "0x42" "'\\B'" "0" "\n++") = false := by kernel_rfl
theorem unpaired : test (loop "0x42,0x41" "'\\B'" "1") = false := by kernel_rfl
theorem boundary : test (pair "String.fromCharCode(0x)" "'\\0'") = false := by kernel_rfl
theorem suffix : test (pair "String.fromCharCode(0x00A0n)" "'\\u00a0'") = false := by kernel_rfl
theorem octal : test (pair "'\\101'" "'A'") = false := by kernel_rfl
theorem malformed : test (pair "'\\x3'" "'3'") = false := by kernel_rfl
theorem empty : test "" = false := by kernel_rfl
theorem extra : test (loop "0x42" "'B'" "0" ++ "index++;") = false := by kernel_rfl
theorem shadow : test ("var String;" ++ pair "'\\x33'" "'3'") = false := by kernel_rfl
theorem no_throw_gap : test "if('0'!=='0'){throw\nnew Test262Error('a');}" = false := by kernel_rfl


end JsProof.Test262.StringUnits.Tests

#print axioms JsProof.Test262.StringUnits.method
#print axioms JsProof.Test262.StringUnits.Available
#print axioms JsProof.Test262.StringUnits.available
#print axioms JsProof.Test262.StringUnits.Input
#print axioms JsProof.Test262.StringUnits.value
#print axioms JsProof.Test262.StringUnits.call
#print axioms JsProof.Test262.StringUnits.Invoke
#print axioms JsProof.Test262.StringUnits.call_iff
#print axioms JsProof.Test262.StringUnits.Invoke.unit
#print axioms JsProof.Test262.StringUnits.Invoke.unique
#print axioms JsProof.Test262.StringUnits.Expr
#print axioms JsProof.Test262.StringUnits.append
#print axioms JsProof.Test262.StringUnits.eval
#print axioms JsProof.Test262.StringUnits.Evaluated
#print axioms JsProof.Test262.StringUnits.eval_iff
#print axioms JsProof.Test262.StringUnits.leading
#print axioms JsProof.Test262.StringUnits.Question
#print axioms JsProof.Test262.StringUnits.equal
#print axioms JsProof.Test262.StringUnits.Agrees
#print axioms JsProof.Test262.StringUnits.equal_iff
#print axioms JsProof.Test262.StringUnits.series
#print axioms JsProof.Test262.StringUnits.series_iff
#print axioms JsProof.Test262.StringUnits.Column
#print axioms JsProof.Test262.StringUnits.Column.left
#print axioms JsProof.Test262.StringUnits.Column.right
#print axioms JsProof.Test262.StringUnits.Column.convert
#print axioms JsProof.Test262.StringUnits.names
#print axioms JsProof.Test262.StringUnits.Table
#print axioms JsProof.Test262.StringUnits.convert
#print axioms JsProof.Test262.StringUnits.Matched
#print axioms JsProof.Test262.StringUnits.convert_iff
#print axioms JsProof.Test262.StringUnits.compare
#print axioms JsProof.Test262.StringUnits.Matches
#print axioms JsProof.Test262.StringUnits.compare_iff
#print axioms JsProof.Test262.StringUnits.Matches.length
#print axioms JsProof.Test262.StringUnits.text
#print axioms JsProof.Test262.StringUnits.Matches.position
#print axioms JsProof.Test262.StringUnits.Table.heap
#print axioms JsProof.Test262.StringUnits.DenseRead
#print axioms JsProof.Test262.StringUnits.dense
#print axioms JsProof.Test262.StringUnits.PairAt
#print axioms JsProof.Test262.StringUnits.pair
#print axioms JsProof.Test262.StringUnits.test
#print axioms JsProof.Test262.StringUnits.Iterate
#print axioms JsProof.Test262.StringUnits.Iterate.deterministic
#print axioms JsProof.Test262.StringUnits.Complete
#print axioms JsProof.Test262.StringUnits.Complete.active
#print axioms JsProof.Test262.StringUnits.Complete.exit
#print axioms JsProof.Test262.StringUnits.Complete.traversal
#print axioms JsProof.Test262.StringUnits.Complete.loop
#print axioms JsProof.Test262.StringUnits.Complete.result
#print axioms JsProof.Test262.StringUnits.execute
#print axioms JsProof.Test262.StringUnits.execute_iff
#print axioms JsProof.Test262.StringUnits.Tokens
#print axioms JsProof.Test262.StringUnits.scan
#print axioms JsProof.Test262.StringUnits.lex
#print axioms JsProof.Test262.StringUnits.Program
#print axioms JsProof.Test262.StringUnits.Read.nat
#print axioms JsProof.Test262.StringUnits.Read.input
#print axioms JsProof.Test262.StringUnits.Read.callee
#print axioms JsProof.Test262.StringUnits.Read.expr
#print axioms JsProof.Test262.StringUnits.Read.diagnostic
#print axioms JsProof.Test262.StringUnits.Read.question
#print axioms JsProof.Test262.StringUnits.Read.questions
#print axioms JsProof.Test262.StringUnits.Read.column
#print axioms JsProof.Test262.StringUnits.Read.array
#print axioms JsProof.Test262.StringUnits.Read.index
#print axioms JsProof.Test262.StringUnits.Read.left
#print axioms JsProof.Test262.StringUnits.Read.body
#print axioms JsProof.Test262.StringUnits.Read.loop
#print axioms JsProof.Test262.StringUnits.parse
#print axioms JsProof.Test262.StringUnits.evalScript
#print axioms JsProof.Test262.StringUnits.Proved
#print axioms JsProof.Test262.StringUnits.check
#print axioms JsProof.Test262.StringUnits.checked
#print axioms JsProof.Test262.StringUnits.check_iff
#print axioms JsProof.Test262.StringUnits.Pass
#print axioms JsProof.Test262.StringUnits.pass_both
#print axioms JsProof.Test262.StringUnits.replay
#print axioms JsProof.Test262.StringUnits.end_index
#print axioms JsProof.Test262.StringUnits.Tests.direct
#print axioms JsProof.Test262.StringUnits.Tests.decimal
#print axioms JsProof.Test262.StringUnits.Tests.high_surrogate
#print axioms JsProof.Test262.StringUnits.Tests.truncated
#print axioms JsProof.Test262.StringUnits.Tests.bounded_loop
#print axioms JsProof.Test262.StringUnits.Tests.words
#print axioms JsProof.Test262.StringUnits.Tests.short_loop
#print axioms JsProof.Test262.StringUnits.Tests.long_loop
#print axioms JsProof.Test262.StringUnits.Tests.changed
#print axioms JsProof.Test262.StringUnits.Tests.gap
#print axioms JsProof.Test262.StringUnits.Tests.unpaired
#print axioms JsProof.Test262.StringUnits.Tests.boundary
#print axioms JsProof.Test262.StringUnits.Tests.suffix
#print axioms JsProof.Test262.StringUnits.Tests.octal
#print axioms JsProof.Test262.StringUnits.Tests.malformed
#print axioms JsProof.Test262.StringUnits.Tests.empty
#print axioms JsProof.Test262.StringUnits.Tests.extra
#print axioms JsProof.Test262.StringUnits.Tests.shadow
#print axioms JsProof.Test262.StringUnits.Tests.no_throw_gap
