import Test262CallCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallCapture.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def closed (body probe : String) :=
  "var probe;(function(){" ++ body ++ "probe=function(){return x;};}());var x='B';assert.sameValue(probe()," ++ probe ++ ");assert.sameValue(x,'B');"
def named (returning : String) :=
  "var n='outer';var probeBefore=function(){return n;};var probeBody;var func=function n(){var n;probeBody=function(){" ++ returning ++ "};};func();assert.sameValue(probeBefore(),'outer');assert.sameValue(probeBody(),undefined);"

theorem retained : test (closed "let x='A';" "'A'") = true := by kernel_rfl
theorem unnamed : test (named "return n;") = true := by kernel_rfl
theorem wrong : test (closed "var x='A';" "'B'") = false := by kernel_rfl
theorem noValue : test (closed "var x;" "undefined") = true := by kernel_rfl
theorem wrongSlot : test (named "return probeBefore;") = false := by kernel_rfl
theorem automatic : test (named "return\nn;") = false := by kernel_rfl
theorem modified : test (named "return n;" ++ "probeBody();") = false := by kernel_rfl
theorem different : check ⟨true,[5],.lexical [6],.string [6],.string [5]⟩ = false := by kernel_rfl
theorem uninitialized : check ⟨true,[5],.variable none,.string [5],.string [5]⟩ = false := by kernel_rfl


end JsProof.Test262.CallCapture.Tests

#print axioms JsProof.Test262.CallCapture.text
#print axioms JsProof.Test262.CallCapture.lex
#print axioms JsProof.Test262.CallCapture.Tokens
#print axioms JsProof.Test262.CallCapture.Declaration
#print axioms JsProof.Test262.CallCapture.Declaration.value
#print axioms JsProof.Test262.CallCapture.Declaration.lexicalSlot
#print axioms JsProof.Test262.CallCapture.Expected
#print axioms JsProof.Test262.CallCapture.Expected.value
#print axioms JsProof.Test262.CallCapture.Program
#print axioms JsProof.Test262.CallCapture.Read.assign
#print axioms JsProof.Test262.CallCapture.Read.declaration
#print axioms JsProof.Test262.CallCapture.Read.probe
#print axioms JsProof.Test262.CallCapture.Read.same
#print axioms JsProof.Test262.CallCapture.Read.closed
#print axioms JsProof.Test262.CallCapture.Read.named
#print axioms JsProof.Test262.CallCapture.parse
#print axioms JsProof.Test262.CallCapture.name
#print axioms JsProof.Test262.CallCapture.destination
#print axioms JsProof.Test262.CallCapture.global
#print axioms JsProof.Test262.CallCapture.allocate
#print axioms JsProof.Test262.CallCapture.fresh
#print axioms JsProof.Test262.CallCapture.extent
#print axioms JsProof.Test262.CallCapture.activation
#print axioms JsProof.Test262.CallCapture.owner
#print axioms JsProof.Test262.CallCapture.Closure
#print axioms JsProof.Test262.CallCapture.Closure.read
#print axioms JsProof.Test262.CallCapture.Closure.Invoked
#print axioms JsProof.Test262.CallCapture.Closure.invoked
#print axioms JsProof.Test262.CallCapture.initial
#print axioms JsProof.Test262.CallCapture.close
#print axioms JsProof.Test262.CallCapture.bodyStart
#print axioms JsProof.Test262.CallCapture.instantiate
#print axioms JsProof.Test262.CallCapture.inner
#print axioms JsProof.Test262.CallCapture.ResultState
#print axioms JsProof.Test262.CallCapture.run
#print axioms JsProof.Test262.CallCapture.bodyProbe
#print axioms JsProof.Test262.CallCapture.globalProbe
#print axioms JsProof.Test262.CallCapture.laterGlobal
#print axioms JsProof.Test262.CallCapture.installed
#print axioms JsProof.Test262.CallCapture.shadows
#print axioms JsProof.Test262.CallCapture.noInitializer
#print axioms JsProof.Test262.CallCapture.reread
#print axioms JsProof.Test262.CallCapture.globalReplacement
#print axioms JsProof.Test262.CallCapture.outerReplacement
#print axioms JsProof.Test262.CallCapture.Closure.returns
#print axioms JsProof.Test262.CallCapture.pair
#print axioms JsProof.Test262.CallCapture.observed
#print axioms JsProof.Test262.CallCapture.pair_eq
#print axioms JsProof.Test262.CallCapture.check
#print axioms JsProof.Test262.CallCapture.Effects
#print axioms JsProof.Test262.CallCapture.check_iff
#print axioms JsProof.Test262.CallCapture.Pass
#print axioms JsProof.Test262.CallCapture.pass_both
#print axioms JsProof.Test262.CallCapture.replay
#print axioms JsProof.Test262.CallCapture.Tests.retained
#print axioms JsProof.Test262.CallCapture.Tests.unnamed
#print axioms JsProof.Test262.CallCapture.Tests.wrong
#print axioms JsProof.Test262.CallCapture.Tests.noValue
#print axioms JsProof.Test262.CallCapture.Tests.wrongSlot
#print axioms JsProof.Test262.CallCapture.Tests.automatic
#print axioms JsProof.Test262.CallCapture.Tests.modified
#print axioms JsProof.Test262.CallCapture.Tests.different
#print axioms JsProof.Test262.CallCapture.Tests.uninitialized
