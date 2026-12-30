import Test262TemporalZoneTypesRun
import Test262TemporalZoneTypesRead

/-!
Source-bound proofs for both strictness modes with universal and
inhabited execution witnesses.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZoneTypes
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method)
open TemporalInvalid (Realm Site Ready)
open TemporalTypes (TypeErrorInfo Fault errors Part)
open TemporalCalendar (Sample Row Cell)
open TemporalZoneWrong (Bad failure checkRows)
open TemporalRound (Point Held Created)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w u t z : World S} {i j k fn : ObjectId} {r : Realm}
  {te : TypeErrorInfo} {p : Program} {b : Entry} {d strict : Bool} {v : V}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r te fn, ∃ w z : World Unit, Live r te fn p.entry w ∧ Executed strict p r te fn w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  have live := Example.live p.entry
  obtain ⟨z,run⟩ := proof _ _ _ _ _ live
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,_,live,run⟩

end JsProof.Test262.TemporalZoneTypes
