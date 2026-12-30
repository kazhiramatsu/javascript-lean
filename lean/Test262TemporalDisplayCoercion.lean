import Test262TemporalDisplayCoercionRun

/-!
Join recognition, exceptional conversions and the observed call for
every initial realm satisfying the helper and built-in assumptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CoerceOption (Sample Plan negatives fault)
open Objects.Temporal.Options (Field ascii)
open TemporalStringOption (Clear Walk Entry Bound Setup)
open TemporalRound (Point Converted)
open TemporalInvalid (Realm Site)
open TemporalTypes (Global TypeErrorInfo)
open TemporalLex (take word string arrow Reader)
variable {p : Program} {a : Point} {r : Realm} {e : TypeErrorInfo} {i : ObjectId}
variable {S : Type} {strict : Bool} {w t z : World S}

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r e a, ∃ w t : World Unit, Global r e p.source.site w ∧ Clear r w ∧
      Checked p a ∧ Executed strict r e p a w t

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized (verified ok strict)⟩

end JsProof.Test262.TemporalDisplayCoercion
