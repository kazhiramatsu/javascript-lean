import Test262TemporalLunarPairFragments

/-!
Bind the complete Script to one array traversal in each admissible
realm. A concrete host satisfies the hypotheses in both modes.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalDistance (Live)

def Certified (strict : Bool) (effective : String) :=
  ∃ p, Bound strict effective p ∧ Verified strict p ∧
    ∃ r, ∃ w t : World Unit, Live r p.layout.params w ∧ Executed strict r p w t

theorem prove {src header body : String} (snap : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (ok : check snap.program = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨snap.program,bound snap bind comment strict,valid,realized valid⟩

end JsProof.Test262.TemporalLunarPair
