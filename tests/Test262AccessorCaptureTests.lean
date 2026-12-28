import Test262AccessorCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AccessorCapture.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def probe (fields : String) (a b : String) :=
  "var _;var stringSet;var obj={get [[_='h'+'i']](){return 'r';},set [[_=" ++ fields ++
    "]](param){stringSet=param;}};assert.sameValue(obj['hi'],'r');obj['" ++ a ++
    "']='v';assert.sameValue(stringSet,'" ++ b ++ "');"

theorem paired : test (probe "''+'hi'" "hi" "v") = true := by kernel_rfl

theorem distinct : test (probe "'x'+'y'" "xy" "v") = true := by kernel_rfl

theorem missedSetter : test (probe "'x'+'y'" "xx" "v") = false := by kernel_rfl

theorem wrongCapture : test (probe "'h'+'i'" "hi" "r") = false := by kernel_rfl
theorem secondElement : test (probe "'h'+'i',2" "hi" "v") = false := by kernel_rfl
theorem mutation : test (probe "'h'+stringSet" "hi" "v") = false := by kernel_rfl
theorem builtin : test (probe "'to'+'String'" "toString" "v") = false := by kernel_rfl


end JsProof.Test262.AccessorCapture.Tests

#print axioms JsProof.Test262.AccessorCapture.Single.Val
#print axioms JsProof.Test262.AccessorCapture.Single.Store
#print axioms JsProof.Test262.AccessorCapture.Single.box
#print axioms JsProof.Test262.AccessorCapture.Single.base
#print axioms JsProof.Test262.AccessorCapture.Single.ops
#print axioms JsProof.Test262.AccessorCapture.Single.dispatch
#print axioms JsProof.Test262.AccessorCapture.Single.joined
#print axioms JsProof.Test262.AccessorCapture.Single.dispatches
#print axioms JsProof.Test262.AccessorCapture.Single.conversion
#print axioms JsProof.Test262.AccessorCapture.Tokens
#print axioms JsProof.Test262.AccessorCapture.Tag
#print axioms JsProof.Test262.AccessorCapture.lex
#print axioms JsProof.Test262.AccessorCapture.Concat
#print axioms JsProof.Test262.AccessorCapture.Concat.value
#print axioms JsProof.Test262.AccessorCapture.Program
#print axioms JsProof.Test262.AccessorCapture.Read.take
#print axioms JsProof.Test262.AccessorCapture.Read.text
#print axioms JsProof.Test262.AccessorCapture.Read.array
#print axioms JsProof.Test262.AccessorCapture.Read.key
#print axioms JsProof.Test262.AccessorCapture.Read.same
#print axioms JsProof.Test262.AccessorCapture.Read.script
#print axioms JsProof.Test262.AccessorCapture.parse
#print axioms JsProof.Test262.AccessorCapture.parse_iff
#print axioms JsProof.Test262.AccessorCapture.Point
#print axioms JsProof.Test262.AccessorCapture.atom
#print axioms JsProof.Test262.AccessorCapture.item
#print axioms JsProof.Test262.AccessorCapture.assign
#print axioms JsProof.Test262.AccessorCapture.add
#print axioms JsProof.Test262.AccessorCapture.guarded
#print axioms JsProof.Test262.AccessorCapture.Added
#print axioms JsProof.Test262.AccessorCapture.added
#print axioms JsProof.Test262.AccessorCapture.readKey
#print axioms JsProof.Test262.AccessorCapture.writeKey
#print axioms JsProof.Test262.AccessorCapture.use
#print axioms JsProof.Test262.AccessorCapture.Observed
#print axioms JsProof.Test262.AccessorCapture.observed
#print axioms JsProof.Test262.AccessorCapture.begin
#print axioms JsProof.Test262.AccessorCapture.run
#print axioms JsProof.Test262.AccessorCapture.check
#print axioms JsProof.Test262.AccessorCapture.Effects
#print axioms JsProof.Test262.AccessorCapture.check_iff
#print axioms JsProof.Test262.AccessorCapture.Pass
#print axioms JsProof.Test262.AccessorCapture.pass_both
#print axioms JsProof.Test262.AccessorCapture.replay
#print axioms JsProof.Test262.AccessorCapture.Tests.paired
#print axioms JsProof.Test262.AccessorCapture.Tests.distinct
#print axioms JsProof.Test262.AccessorCapture.Tests.missedSetter
#print axioms JsProof.Test262.AccessorCapture.Tests.wrongCapture
#print axioms JsProof.Test262.AccessorCapture.Tests.secondElement
#print axioms JsProof.Test262.AccessorCapture.Tests.mutation
#print axioms JsProof.Test262.AccessorCapture.Tests.builtin
