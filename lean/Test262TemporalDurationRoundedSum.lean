import Test262TemporalDurationRoundedSumRead

/-!
Each accepted source proves two precision losses, exact formatting of the first stored value and equality of the results under the Duration comparison algorithm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationRoundedSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DurationRoundedSum
open Objects.Temporal.SubsecondShift (maximum)
open Rounding (orient)
open Resolution (field Captured save Saved)
open TemporalDurationExcess (action signs adjust Sign)
open TemporalInvalid (Realm Live MemberLookup Enters)
open TemporalDurationString (Stored Make make_duration)
open TemporalTypes (Bag Part Clean durationKeys duration)
open TemporalBuiltin (ValueSlot Resolved resolved)
open GeneratorMeta (V key ascii)
open TemporalRound (Held)
open TemporalRelativeType (point)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {e : Env} {n out : Int} {diff next : Nat} {txt : Text}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized ok strict⟩

end JsProof.Test262.TemporalDurationRoundedSum
