import Test262TemporalFutureRead
import Test262TemporalFutureLoop

/-!
The certificate binds each source byte to both Script modes. The helper
roster is fixed, but neither the choice of host calendars within the
model nor the initial live intrinsic realm is fixed by the certificate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalFuture
