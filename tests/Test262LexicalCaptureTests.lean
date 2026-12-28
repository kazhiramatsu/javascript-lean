import Test262LexicalCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalCapture.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def sample (v : String) :=
  "let x='a';var probeBefore=function(){return x;};var probeInside;" ++
  "{let x='b';probeInside=function(){return x;};}" ++
  "assert.sameValue(probeBefore(),'" ++ v ++ "');assert.sameValue(probeInside(),'b');"

theorem earlier : accepted (sample "a") = true := by kernel_rfl
theorem different : accepted (sample "b") = false := by kernel_rfl
def lateSample (ret : String) :=
  "var probe;{let x='z';probe=function(){return" ++ ret ++ "x;};}" ++
  "let x='y';assert.sameValue(x,'y');assert.sameValue(probe(),'z');"

theorem later : accepted (lateSample " ") = true := by kernel_rfl
theorem restricted : accepted (lateSample "/*\n*/") = false := by kernel_rfl
theorem extra : accepted (lateSample " " ++ "probe();") = false := by kernel_rfl

def hoisted (want : String) :=
  "var x='a';var probeBefore=function(){return x;};var probeInside;" ++
  "{var x='b';probeInside=function(){return x;};}" ++
  "assert.sameValue(probeBefore(),'" ++ want ++ "','reference preceding statement');" ++
  "assert.sameValue(probeInside(),'b','reference within statement');" ++
  "assert.sameValue(x,'b','reference following statement');"

theorem overwritten : accepted (hoisted "b") = true := by kernel_rfl
theorem no_copy : accepted (hoisted "a") = false := by kernel_rfl

end JsProof.Test262.LexicalCapture.Tests

#print axioms JsProof.Test262.LexicalCapture.Kind
#print axioms JsProof.Test262.LexicalCapture.Input
#print axioms JsProof.Test262.LexicalCapture.Input.result
#print axioms JsProof.Test262.LexicalCapture.begin
#print axioms JsProof.Test262.LexicalCapture.before
#print axioms JsProof.Test262.LexicalCapture.capture
#print axioms JsProof.Test262.LexicalCapture.visit
#print axioms JsProof.Test262.LexicalCapture.Report
#print axioms JsProof.Test262.LexicalCapture.run
#print axioms JsProof.Test262.LexicalCapture.address
#print axioms JsProof.Test262.LexicalCapture.readFirst
#print axioms JsProof.Test262.LexicalCapture.timing
#print axioms JsProof.Test262.LexicalCapture.bound
#print axioms JsProof.Test262.LexicalCapture.at_capture
#print axioms JsProof.Test262.LexicalCapture.after_scope
#print axioms JsProof.Test262.LexicalCapture.alter
#print axioms JsProof.Test262.LexicalCapture.changed
#print axioms JsProof.Test262.LexicalCapture.slot
#print axioms JsProof.Test262.LexicalCapture.global
#print axioms JsProof.Test262.LexicalCapture.innerName
#print axioms JsProof.Test262.LexicalCapture.heap
#print axioms JsProof.Test262.LexicalCapture.noCall
#print axioms JsProof.Test262.LexicalCapture.descriptors
#print axioms JsProof.Test262.LexicalCapture.inner
#print axioms JsProof.Test262.LexicalCapture.before_probe
#print axioms JsProof.Test262.LexicalCapture.metadata
#print axioms JsProof.Test262.LexicalCapture.object_x
#print axioms JsProof.Test262.LexicalCapture.Program
#print axioms JsProof.Test262.LexicalCapture.matchesEnd
#print axioms JsProof.Test262.LexicalCapture.confirms
#print axioms JsProof.Test262.LexicalCapture.check
#print axioms JsProof.Test262.LexicalCapture.Correct
#print axioms JsProof.Test262.LexicalCapture.last_iff
#print axioms JsProof.Test262.LexicalCapture.confirms_iff
#print axioms JsProof.Test262.LexicalCapture.Observed
#print axioms JsProof.Test262.LexicalCapture.check_iff
#print axioms JsProof.Test262.LexicalCapture.lex
#print axioms JsProof.Test262.LexicalCapture.declaration
#print axioms JsProof.Test262.LexicalCapture.function
#print axioms JsProof.Test262.LexicalCapture.assertion
#print axioms JsProof.Test262.LexicalCapture.late
#print axioms JsProof.Test262.LexicalCapture.early
#print axioms JsProof.Test262.LexicalCapture.parse
#print axioms JsProof.Test262.LexicalCapture.Pass
#print axioms JsProof.Test262.LexicalCapture.pass_both
#print axioms JsProof.Test262.LexicalCapture.replay
#print axioms JsProof.Test262.LexicalCapture.Tests.earlier
#print axioms JsProof.Test262.LexicalCapture.Tests.different
#print axioms JsProof.Test262.LexicalCapture.Tests.later
#print axioms JsProof.Test262.LexicalCapture.Tests.restricted
#print axioms JsProof.Test262.LexicalCapture.Tests.extra
#print axioms JsProof.Test262.LexicalCapture.Tests.overwritten
#print axioms JsProof.Test262.LexicalCapture.Tests.no_copy
