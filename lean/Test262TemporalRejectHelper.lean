import Test262TemporalRejectHelperRun

/-!
For every strictness setting, both executions have a concrete live
witness as well as a result quantified over all valid initial heaps.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRejectHelper
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Fixture Row Attempt Live Ready Caught Shared Loaded)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalLex (Reader take word arrow family string)
open TemporalRejectStrings (Bound)
open TemporalInvalid (Unpack)

def Verified (strict : Bool) : Program → Prop
  | .ordinary _ p => TemporalRejectStrings.Verified strict p ∧
      ∃ r, ∃ w : World Unit, Live r p.site w ∧ TemporalRejectStrings.Executed strict p r w
  | .factory => yearSite.target.Listed ∧
      (∀ (S : Type) (r : Realm) (w : World S), Live r yearSite w → Executed strict r w) ∧
      ∃ r, ∃ w : World Unit, Live r yearSite w ∧ Executed strict r w

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem verified {p : Program} (ok : check p = true) (strict : Bool) : Verified strict p := by
  cases p with
  | ordinary _ p =>
    have valid := TemporalRejectStrings.verified (p := p) ok strict
    exact ⟨valid,TemporalRejectStrings.realized valid⟩
  | factory =>
    rw [check,Bool.and_eq_true] at ok
    have live := TemporalInvalid.Example.live yearSite
    exact ⟨TemporalBuiltin.listed ok.1,fun _ _ _ pre => executed strict pre ok.2,
      _,_,live,executed strict live ok.2⟩

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalRejectHelper
