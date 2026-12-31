import Test262TemporalPartialAccessRead

/-!
Certify the original Script in both modes, with a concrete witness and the
universal clock and heap theorem.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPartialAccess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.Partial (excluded)
variable {S : Type} {base w t u v : World S} {r : Realm} {f : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

open TemporalPartial.Initial (realm err world)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ t, Executed strict (realm .dateTime) err (fun _ => Now.epoch) p {} world t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have v : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,v,realized v⟩

end JsProof.Test262.TemporalPartialAccess
