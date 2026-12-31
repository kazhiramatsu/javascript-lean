import Test262TemporalDurationOrderRead

/-!
Certify the complete comparison script in both strictness modes. The existence witness and universal statement use the same intrinsic preconditions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationOrder
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalConstruct (Input)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalRelativeReject (Action Method)
open TemporalRelativeCalendar (Scope)
open TemporalRelativeType (point duration Context)
open TemporalRound (Held Created)
open DurationOrder (resolve Computes)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k fn : ObjectId} {r : Realm} {e : TypeErrorInfo}
  {strict : Bool} {a b d : Duration} {x : String}
variable {p : Program}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r e fn, ∃ w z : World Unit, Scope r e fn realmKey w ∧ Executed strict p r e w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  have home := TemporalRelativeCalendar.Example.scope realmKey
  obtain ⟨z,run⟩ := proof _ _ _ _ _ home
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,_,home,run⟩

end JsProof.Test262.TemporalDurationOrder
