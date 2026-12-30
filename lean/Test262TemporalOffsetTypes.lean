import Test262TemporalOffsetTypesProof
import Test262TemporalOffsetTypesParse

/-!
Both Script modes have a witness and execute on every matching
realm with a clean option prototype and ordinary object conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOffsetTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Global Caught Fault Part)
open TemporalCalendar (Sample Make)
open TemporalRound (Held Created Point)
open GeneratorMeta (V key ascii)
open TemporalZoneTypes (Plain Encoded encoded)
variable {S : Type} {w t u z : World S} {r : Realm} {te : TypeErrorInfo}
  {b : Entry} {p : Program} {strict : Bool} {v : V} {x : Text} {opt : Option Text}
  {i j k : ObjectId} {m : Method} {a : TemporalZoneBag.Kind} {fn : ObjectId}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r te fn, ∃ w z : World Unit, Home r te fn p.entry w ∧ Executed strict p r te fn w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  obtain ⟨r,te,fn,w,h⟩ := possible p.entry
  obtain ⟨z,run⟩ := proof _ _ _ _ _ h
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,_,h,run⟩

end JsProof.Test262.TemporalOffsetTypes
