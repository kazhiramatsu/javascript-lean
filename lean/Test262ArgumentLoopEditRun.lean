import Test262ArgumentLoopEditRead

/-! Strictness affects creation of the arguments object. The two Script runs are checked and certified independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentLoopEdit
open Objects
open Values (Datum Text)
open DescriptorScripts (Statement)
open ArgumentScripts (Frame Steps)

def check (p : Program) := all false [] p && all true [] p
def Verified (p : Program) := ∀ strict, Runs strict [] p

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  intro strict
  cases strict
  · exact runs l
  · exact runs r

end JsProof.Test262.ArgumentLoopEdit
