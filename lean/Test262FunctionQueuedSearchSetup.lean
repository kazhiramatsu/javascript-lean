import Test262FunctionQueuedSearchHeap

/-! The prototype replacement and creation of q are ordinary successful writes. The global binding contains undefined until startSearch stores the first event. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionQueuedSearch
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open FunctionReturn (Env Frame enter)
open FunctionHeritage (take tight startOf assertion Picked Written project put)

theorem writes : Written starting timer (key "prototype") prototypeId replacement ∧
    Written replacement timer (key "q") queue ready :=
  ⟨set_iff.mpr rfl,set_iff.mpr rfl⟩

theorem empty_arrays :
    Arrays.literal (some 1) [] = some empty ∧ ready.node tags = some empty ∧
    ready.node queue = some empty ∧ tags ≠ queue :=
  ⟨rfl,rfl,rfl,by decide⟩

theorem later_initial :
    Get FunctionSurface.call ready globalId (key "later") (.object globalId) 4 (.normal .undef,ready) :=
  get_iff.mpr rfl

end JsProof.Test262.FunctionQueuedSearch
