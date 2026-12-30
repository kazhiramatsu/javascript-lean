import Test262TemporalShiftErrorRun

/-!
Tie both modes to the checked source bytes. The resulting proof is universal over the initial context and includes a concrete execution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

abbrev Tokens := TemporalLex.Tokens

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ e, ∃ w t : World Unit, Context e p.first.family w ∧ Executed strict e p w t

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalShiftError
