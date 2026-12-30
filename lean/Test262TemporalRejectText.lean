import Test262TemporalRejectTextRun
import Test262TemporalRejectTextRepeat

/-!
Closed strings, arrays and repeated numeric fields. No result is
inferred from an unsuccessful partial value conversion. Each admitted
invocation has a receiver, an argument and a specific rejection.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectText
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalInvalid (Invoked Setup Built text)
open TemporalRejectStrings (Bound beginCall)
open RejectText (duration long repeated numeral)

def Verified (strict : Bool) (p : Program) :=
  p.site.target.Listed ∧ permitted p.site = true ∧
    ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w → Executed strict p r w

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨permit,listed⟩,ready⟩,body⟩ := ok
  exact ⟨TemporalBuiltin.listed listed,permit,fun _ _ _ live => execute strict live ready body⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ r, ∃ w : World Unit, Live r p.site w ∧ Executed strict p r w

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have valid := verified ok strict
  have live := TemporalInvalid.Example.live p.site
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,valid,_,_,live,valid.2.2 _ _ _ live⟩

end JsProof.Test262.TemporalRejectText
