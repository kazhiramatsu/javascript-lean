import Test262TemporalStringSumRead

/-!
The complete script includes one valid ISO string argument and another missing the duration designator. Both calls use the same initialized receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringSum
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Resolution (save Saved)
open DurationTime (sum Sum)
open TemporalDurationExcess (action signs adjust Env Context)
open TemporalInvalid (Realm MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalCalendarSum (Converted stringInput)
open TemporalDurationExactSum (Record fields actual usable From create fresh)
open TemporalTypes (Part)
open TemporalBuiltin (Resolved)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u v z : World S} {i j k : ObjectId} {e : Env}
  {sub strict : Bool} {a b c d : Duration} {r : Realm} {s bad : Text} {xs : List Literal}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ e, ∃ w t : World Unit, Context e p.subtract w ∧ Executed strict e w p t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized ok strict⟩

end JsProof.Test262.TemporalStringSum
