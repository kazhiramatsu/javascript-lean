import Test262TemporalOverflowReadRun

/-!
Tie the original Script through the lexer and parser to the universally quantified execution and to a concrete witness.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}
open TemporalObserved (Handles Installed install)
variable {strict : Bool} {j k : ObjectId} {q : World S}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r e, ∃ w t : World Unit, Context r e p.family w ∧ Executed strict r e w t p

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalOverflowRead
