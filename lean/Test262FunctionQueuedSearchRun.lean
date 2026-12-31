import Test262FunctionQueuedSearchParse

/-! A checked listener discloses the suffix of the original UTF-16 string. This observation comes from the second event, not the first one. -/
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

theorem disclosed {p : Program} {want : Text}
    (ok : check p = true) (present : p.additional = some want) :
    let h := finalState true p.query p.pos
    Get FunctionSurface.call h 19 (key "query") (.object 19) 4 (.normal (boxed want),h) := by
  have result := (verified ok).2.2
  rw [present] at result
  exact result

end JsProof.Test262.FunctionQueuedSearch
