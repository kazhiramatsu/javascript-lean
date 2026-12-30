import Test262TemporalNudgeLimitRun

/-!
Script evidence for both difference operations, down to the invalid
end date of the unrounded comparison interval.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNudgeLimit
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string arrow)
open TemporalInvalid (Site Realm Live Ready Caught)
open TemporalPrecision (Pristine Bag Seen)
open TemporalRound (Point Held Created Converted)
open Objects.Temporal.Options (Field Measure Step)
open GeneratorMeta (ascii key V)
open Objects.Temporal.NudgeLimit (largest Failed)
open TopLevel (Env globalWrite)
variable {p : Program} {a b : Point} {r : Realm} {fn i j k : ObjectId}
variable {S : Type} {strict : Bool} {w t z h : World S}

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r fn a b, ∃ w z : World Unit, Live r p.site w ∧ Pristine r fn w ∧
      Checked p a b ∧ Run strict r fn p a b w z

theorem prove {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict,realized (verified ok strict)⟩

end JsProof.Test262.TemporalNudgeLimit
