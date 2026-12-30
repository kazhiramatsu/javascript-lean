import Test262TemporalRejectStringsWalk
import Test262TemporalRejectStringsRead

/-!
The universal execution theorem also has a concrete live realm.
The same source admits both strictness settings.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectStrings
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)

theorem realized {p : Program} {strict : Bool} (ok : Verified strict p) :
    ∃ r, ∃ w : World Unit, Live r p.site w ∧ Executed strict p r w :=
  ⟨_,_,TemporalInvalid.Example.live _,ok.2.2.2.2 _ _ _ (TemporalInvalid.Example.live _)⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r, ∃ w : World Unit, Live r p.site w ∧ Executed strict p r w

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,realized valid⟩

end JsProof.Test262.TemporalRejectStrings
