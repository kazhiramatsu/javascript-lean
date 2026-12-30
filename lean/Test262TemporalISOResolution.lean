import Test262TemporalISOResolutionRead

/-!
Link each original Script mode to the heap execution of a nonempty list of ISO property-bag conversion failures.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalISOResolution
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Verified strict p ∧ ∃ t, Executed strict TemporalDurationReject.Example.realm ⟨8,9⟩ 11
      p.family (initial p.family) p.trials t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have v : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,v,realized v⟩

end JsProof.Test262.TemporalISOResolution
