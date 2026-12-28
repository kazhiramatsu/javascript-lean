import Test262ComputedNumeric
import Test262Reflexivity

set_option Elab.async false
set_option exponentiation.threshold 4096
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ComputedNumeric.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

theorem scientific :
    test "var object={[1e55]:'x',[1.2]:'y',}; assert.sameValue(object['1e+55'],'x','scale'); assert.sameValue(object['1.2'],'y','point');" = true := by kernel_rfl

theorem wrongScale :
    test "var object={[1e55]:'x',};assert.sameValue(object['1e55'],'x','missing plus');" = false := by kernel_rfl

theorem zeroReplacement :
    test "var object={[-0]:'a',[0]:'b',[NaN]:'n',};assert.sameValue(object[-0],'b','replacement');assert.sameValue(object[NaN],'n','nan');" = true := by kernel_rfl

theorem tiny :
    test "var object={[0.000001]:'x',};assert.sameValue(object['0.000001'],'x','cutoff');" = true := by kernel_rfl

theorem bothSigns :
    test "var object={[Infinity]:'pos',[-Infinity]:'neg',};assert.sameValue(object['Infinity'],'pos','positive');assert.sameValue(object['-Infinity'],'neg','negative');" = true := by kernel_rfl

theorem wrongExponent :
    test "var object={[1e-6]:'x',};assert.sameValue(object['1e-6'],'x','wrong form');" = false := by kernel_rfl

theorem notNormalized :
    test "var object={[1.20]:'x',};assert.sameValue(object['1.2'],'x','not in profile');" = false := by kernel_rfl

theorem integerSign :
    test "var object={[-0]:'x',};assert.sameValue(object['-0'],'x','signed string');" = false := by kernel_rfl

theorem lengthAmbiguous :
    test "var object={[1000000000000000128]:'x',};assert.sameValue(object['1000000000000000128'],'x','not certified shortest');" = false := by kernel_rfl

theorem noInjected :
    test "var object={[1.2]:'x',};assert.sameValue(object['1.2'],'x','point'); object[0]='x';" = false := by kernel_rfl


end JsProof.Test262.ComputedNumeric.Tests

#print axioms JsProof.Test262.ComputedNumeric.Digits
#print axioms JsProof.Test262.ComputedNumeric.Candidate
#print axioms JsProof.Test262.ComputedNumeric.Shortest
#print axioms JsProof.Test262.ComputedNumeric.Spacing
#print axioms JsProof.Test262.ComputedNumeric.below
#print axioms JsProof.Test262.ComputedNumeric.above
#print axioms JsProof.Test262.ComputedNumeric.cancel_lt
#print axioms JsProof.Test262.ComputedNumeric.lower
#print axioms JsProof.Test262.ComputedNumeric.upper
#print axioms JsProof.Test262.ComputedNumeric.Digits.monotone
#print axioms JsProof.Test262.ComputedNumeric.Spacing.unique
#print axioms JsProof.Test262.ComputedNumeric.Candidate.shortest
#print axioms JsProof.Test262.ComputedNumeric.Shortest.all
#print axioms JsProof.Test262.ComputedNumeric.fixed
#print axioms JsProof.Test262.ComputedNumeric.fixed_eq
#print axioms JsProof.Test262.ComputedNumeric.Shortest.layout
#print axioms JsProof.Test262.ComputedNumeric.up
#print axioms JsProof.Test262.ComputedNumeric.down
#print axioms JsProof.Test262.ComputedNumeric.parts
#print axioms JsProof.Test262.ComputedNumeric.magnitude
#print axioms JsProof.Test262.ComputedNumeric.exact_rank
#print axioms JsProof.Test262.ComputedNumeric.number
#print axioms JsProof.Test262.ComputedNumeric.finite
#print axioms JsProof.Test262.ComputedNumeric.UniqueText
#print axioms JsProof.Test262.ComputedNumeric.finite_unique
#print axioms JsProof.Test262.ComputedNumeric.Tokens
#print axioms JsProof.Test262.ComputedNumeric.lex
#print axioms JsProof.Test262.ComputedNumeric.Numeric
#print axioms JsProof.Test262.ComputedNumeric.Numeric.key
#print axioms JsProof.Test262.ComputedNumeric.signed_zero
#print axioms JsProof.Test262.ComputedNumeric.Entry
#print axioms JsProof.Test262.ComputedNumeric.Access
#print axioms JsProof.Test262.ComputedNumeric.Access.key
#print axioms JsProof.Test262.ComputedNumeric.Probe
#print axioms JsProof.Test262.ComputedNumeric.Program
#print axioms JsProof.Test262.ComputedNumeric.Read.unsigned
#print axioms JsProof.Test262.ComputedNumeric.Read.numeric
#print axioms JsProof.Test262.ComputedNumeric.Read.entries
#print axioms JsProof.Test262.ComputedNumeric.Read.access
#print axioms JsProof.Test262.ComputedNumeric.Read.probe
#print axioms JsProof.Test262.ComputedNumeric.Read.probes
#print axioms JsProof.Test262.ComputedNumeric.parse
#print axioms JsProof.Test262.ComputedNumeric.Numeric.Allowed
#print axioms JsProof.Test262.ComputedNumeric.Numeric.all_spellings
#print axioms JsProof.Test262.ComputedNumeric.Access.Allowed
#print axioms JsProof.Test262.ComputedNumeric.Access.all_spellings
#print axioms JsProof.Test262.ComputedNumeric.data
#print axioms JsProof.Test262.ComputedNumeric.install
#print axioms JsProof.Test262.ComputedNumeric.Installed
#print axioms JsProof.Test262.ComputedNumeric.install_iff
#print axioms JsProof.Test262.ComputedNumeric.observe
#print axioms JsProof.Test262.ComputedNumeric.Observed
#print axioms JsProof.Test262.ComputedNumeric.observe_iff
#print axioms JsProof.Test262.ComputedNumeric.Observed.independent
#print axioms JsProof.Test262.ComputedNumeric.MayInstall
#print axioms JsProof.Test262.ComputedNumeric.Installed.all
#print axioms JsProof.Test262.ComputedNumeric.check
#print axioms JsProof.Test262.ComputedNumeric.Effects
#print axioms JsProof.Test262.ComputedNumeric.every_check
#print axioms JsProof.Test262.ComputedNumeric.check_iff
#print axioms JsProof.Test262.ComputedNumeric.Effects.independent
#print axioms JsProof.Test262.ComputedNumeric.Pass
#print axioms JsProof.Test262.ComputedNumeric.pass_both
#print axioms JsProof.Test262.ComputedNumeric.replay
#print axioms JsProof.Test262.ComputedNumeric.Tests.scientific
#print axioms JsProof.Test262.ComputedNumeric.Tests.wrongScale
#print axioms JsProof.Test262.ComputedNumeric.Tests.zeroReplacement
#print axioms JsProof.Test262.ComputedNumeric.Tests.tiny
#print axioms JsProof.Test262.ComputedNumeric.Tests.bothSigns
#print axioms JsProof.Test262.ComputedNumeric.Tests.wrongExponent
#print axioms JsProof.Test262.ComputedNumeric.Tests.notNormalized
#print axioms JsProof.Test262.ComputedNumeric.Tests.integerSign
#print axioms JsProof.Test262.ComputedNumeric.Tests.lengthAmbiguous
#print axioms JsProof.Test262.ComputedNumeric.Tests.noInjected
