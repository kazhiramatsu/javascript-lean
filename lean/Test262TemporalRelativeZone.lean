import Test262TemporalRelativeZoneRead
import Test262TemporalRelativeZoneRun

/-!
Certify both Script modes, including a concrete initial world and
execution for every live realm satisfying the intrinsic assumptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeZone
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRelativeReject (Method Action Home Operands Entered ReadMethod)
open TemporalInvalid (Realm Live Caught text)
open TemporalRound (Point Held Created)
open GeneratorMeta (V key ascii guarded unpack)
open TemporalZoneBag (Civil Convert)
open ZoneString (Zone Verdict)
open ISO.Bounds (zoneNS)
variable {S : Type} {w t v z : World S} {i j k fn : ObjectId} {r : Realm}
  {p : Program} {m : Method} {x : Text} {strict bad : Bool} {q : Zone}

open TemporalRelativeReject (exampleHeap)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn, ∃ w z : World Unit, Home r fn (action p.method) w ∧ Executed strict p r fn w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  have home := exampleHeap (action p.method)
  obtain ⟨z,run⟩ := proof _ _ _ _ home
  exact ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,_,_,_,_,home,run⟩

end JsProof.Test262.TemporalRelativeZone
