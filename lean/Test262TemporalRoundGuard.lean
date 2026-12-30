import Test262TemporalRoundGuardRun
import Test262TemporalRoundGuardRead

/-!
Replay under either Script goal. Provide a concrete initial realm as
well as the theorem for all realms satisfying the intrinsic contracts.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundGuard
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts g, LexedWith lexAll strict effective ts ∧ parse ts = some g ∧ Verified strict g ∧
    ∃ t, Executed strict Initial.realm ⟨8,9⟩ 11 g (Initial.world g.source.family) t

theorem prove {src header body : String} {ts : Tokens} {g : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some g)
    (ok : check g = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  exact ⟨ts,g,lexedWith _ bind comment tokens strict,parsed,proof,realized proof⟩

end JsProof.Test262.TemporalRoundGuard
