import Test262Reflexivity
import Test262DynamicDiagnostic

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDiagnostic.Tests

private def missing : List Modules.File := [⟨"./caller.js","import('');"⟩]
private def nested : List Modules.File :=
  [⟨"./caller.js","let x = 0; while (!x) { x++; import(import(import('./leaf.js'))); };"⟩,
   ⟨"./leaf.js","/* empty */"⟩]

theorem countOne : ∀ strict, Pass .empty strict missing := both (by kernel_rfl)
theorem countTwo : ∀ strict, Pass .nested strict nested := both (by kernel_rfl)


theorem cause : check .empty false nested = false := by kernel_rfl
theorem bad_path : check .nested false
    [⟨"./caller.js","import(import(import('./other.js')));"⟩,⟨"./leaf.js",""⟩] = false :=
  by kernel_rfl

end JsProof.Test262.DynamicDiagnostic.Tests

#print axioms JsProof.Test262.DynamicTiming.Order
#print axioms JsProof.Test262.DynamicTiming.list
#print axioms JsProof.Test262.DynamicTiming.ordered
#print axioms JsProof.Test262.DynamicTiming.two
#print axioms JsProof.Test262.DynamicTiming.exhaustive
#print axioms JsProof.Test262.DynamicTiming.order
#print axioms JsProof.Test262.DynamicTiming.final
#print axioms JsProof.Test262.DynamicTiming.rejected
#print axioms JsProof.Test262.DynamicTiming.Settled
#print axioms JsProof.Test262.DynamicTiming.arrival
#print axioms JsProof.Test262.DynamicTiming.complete
#print axioms JsProof.Test262.DynamicTiming.same_disposition
#print axioms JsProof.Test262.DynamicDiagnostic.Kind
#print axioms JsProof.Test262.DynamicDiagnostic.shape
#print axioms JsProof.Test262.DynamicDiagnostic.check
#print axioms JsProof.Test262.DynamicDiagnostic.Outcome
#print axioms JsProof.Test262.DynamicDiagnostic.confirmed
#print axioms JsProof.Test262.DynamicDiagnostic.Pass
#print axioms JsProof.Test262.DynamicDiagnostic.casesOf
#print axioms JsProof.Test262.DynamicDiagnostic.sound
#print axioms JsProof.Test262.DynamicDiagnostic.both
#print axioms JsProof.Test262.DynamicDiagnostic.Tests.countOne
#print axioms JsProof.Test262.DynamicDiagnostic.Tests.countTwo
#print axioms JsProof.Test262.DynamicDiagnostic.Tests.cause
#print axioms JsProof.Test262.DynamicDiagnostic.Tests.bad_path
