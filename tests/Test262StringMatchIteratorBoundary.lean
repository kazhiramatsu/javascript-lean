import Test262StringMatchIterator
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMatchIterator.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow : accepted "var assert='';assert.compareIterator(assert.matchAll(),[]);" = false := by kernel_rfl

theorem shadow_validator : accepted "var matchValidator='';assert.compareIterator(matchValidator.matchAll(),[]);" = false := by kernel_rfl

theorem shadow_lexical : accepted "var testExtendedCharacterClass='';assert.compareIterator(testExtendedCharacterClass.matchAll(),[]);" = false := by kernel_rfl

theorem shadow_missing : accepted "var undefined='';assert.compareIterator(undefined.matchAll(),[]);" = false := by kernel_rfl

theorem other : accepted "var sample='';assert.compareIterator(sample.matchAll('a'),[]);" = false := by kernel_rfl

theorem list_hole : accepted "var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample),,matchValidator(['null'],6,sample)]);" = false := by kernel_rfl

theorem entries_hole : accepted "var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[matchValidator([,'null'],0,sample),matchValidator(['null'],6,sample)]);" = false := by kernel_rfl

theorem wide : accepted "var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample),matchValidator(['null'],9007199254740992,sample)]);" = false := by kernel_rfl

theorem extra : accepted "var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,sample),matchValidator(['null'],6,sample)]);sample='';" = false := by kernel_rfl

theorem different : accepted "var sample='nullxxnull';assert.compareIterator(wrong.matchAll(null),[matchValidator(['null'],0,sample),matchValidator(['null'],6,sample)]);" = false := by kernel_rfl

theorem unknown : accepted "var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[matchValidator(['null'],0,nothing),matchValidator(['null'],6,sample)]);" = false := by kernel_rfl

theorem receiver : accepted "var sample='nullxxnull';assert.compareIterator(String.prototype.matchAll(null),[matchValidator(['null'],0,sample),matchValidator(['null'],6,sample)]);" = false := by kernel_rfl

theorem custom : accepted "var sample='nullxxnull';assert.compareIterator(sample.matchAll(null),[userValidator(['null'],0,sample),matchValidator(['null'],6,sample)]);" = false := by kernel_rfl

end JsProof.Test262.StringMatchIterator.Boundary

#print axioms JsProof.Test262.StringMatchIterator.Boundary.shadow
#print axioms JsProof.Test262.StringMatchIterator.Boundary.shadow_validator
#print axioms JsProof.Test262.StringMatchIterator.Boundary.shadow_lexical
#print axioms JsProof.Test262.StringMatchIterator.Boundary.shadow_missing
#print axioms JsProof.Test262.StringMatchIterator.Boundary.other
#print axioms JsProof.Test262.StringMatchIterator.Boundary.list_hole
#print axioms JsProof.Test262.StringMatchIterator.Boundary.entries_hole
#print axioms JsProof.Test262.StringMatchIterator.Boundary.wide
#print axioms JsProof.Test262.StringMatchIterator.Boundary.extra
#print axioms JsProof.Test262.StringMatchIterator.Boundary.different
#print axioms JsProof.Test262.StringMatchIterator.Boundary.unknown
#print axioms JsProof.Test262.StringMatchIterator.Boundary.receiver
#print axioms JsProof.Test262.StringMatchIterator.Boundary.custom
