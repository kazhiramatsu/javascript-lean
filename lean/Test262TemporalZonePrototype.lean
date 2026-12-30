import Test262TemporalZonePrototypeRead

/-!
Certify the installed prototype and the two zero lengths after
the complete sequence of Temporal calls in either Script mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonePrototype
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready)
open TemporalPartialAccess (replace Outside)
open TemporalInvalid.Example (ctor box)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved)
open TemporalText (Fresh Returned)
open Rounding (Civil)
open TemporalPrecision (Pristine Bag Seen)
open TemporalInvalid (MemberLookup Enters New)
open TemporalFast (enabled content)

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p n a, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Verified p n a ∧ ∃ t, Executed strict p n a t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  obtain ⟨n,a,v⟩ := verified ok
  exact ⟨ts,p,n,a,lexedWith _ bind comment tokens strict,parsed,v,realized strict v⟩

end JsProof.Test262.TemporalZonePrototype
