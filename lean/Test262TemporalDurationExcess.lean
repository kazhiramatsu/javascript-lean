import Test262TemporalDurationExcessRead

/-!
Prove valid input conversion, precise overflow stage and RangeError completion for the complete script in both modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized ok strict⟩

end JsProof.Test262.TemporalDurationExcess
