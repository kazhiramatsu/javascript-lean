import Test262TemporalLargeShiftRun

/-!
Bind the exact source bytes and the script mode to the checked
date arithmetic, duration property reads, loop and exceptions.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLargeShift
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Realm Live Site Ready Caught)
open TemporalTypes (Bag Stored Available Clean duration validDuration negateDuration)
open TemporalStringPrecision (Bound bound Saved)
open GeneratorMeta (key ascii V)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
variable {S : Type} {r : Realm} {i j k m n off a : ObjectId} {w t z h u : World S}
variable {strict sub : Bool} {row : Row} {ns rows : List Row} {p : Program}
variable {vs : List V} {val : V} {v : Payload}
open TemporalShiftError (site)
open Constrain (Form observe overflow)

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r v, ∃ w z : World Unit, Live r p.site w ∧ Clean r w ∧ Checked p v ∧ Run strict r p v w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized (verified ok strict)⟩

end JsProof.Test262.TemporalLargeShift
