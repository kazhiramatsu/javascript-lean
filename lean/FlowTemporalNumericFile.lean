import FlowTemporalNumericScript

/-!
The VM and the original numeric rejection relation agree on every final
world. Keep the same static checks and initial globals and certify the
number of allocations separately from the tests' exception assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNumericComposition
open Objects Objects.Temporal TemporalNumeric
open TemporalInvalid (Site Realm Fixture Attempt Shared)
open TemporalTypes (Fault Global TypeErrorInfo)
open GeneratorMeta (V key ascii str)
open Values (Text Datum Number)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w u z t : World S} {x v : V} {r : Realm}
  {s : Site} {e : TypeErrorInfo} {i j : ObjectId} {a : Attempt} {b : Option Fixture}
  {strict : Bool} {p : TemporalNumeric.Program} {xs ys : List Attempt} {k : Like.Route}


open TemporalFutureComposition (Growth)

def File (strict : Bool) (p : TemporalNumeric.Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo) (w : World S),
    Global r e p.site w → ∃ t, Trace (program strict r e p) w () t ∧ Growth w t (allocationCount p) 0

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun S r e w live => ?_⟩
    obtain ⟨_,run,_⟩ := all S r e w live
    exact ⟨_,executed_iff.mp run⟩
  · rintro ⟨ok,all⟩
    refine ⟨ok,fun S r e w live => ?_⟩
    obtain ⟨_,ran⟩ := all S r e w live
    exact ⟨_,executed_iff.mpr ran,growth (executed_iff.mpr ran)⟩

theorem realized (ok : File strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Trace (program strict r e p) w () t ∧
      Growth w t (allocationCount p) 0 := by
  obtain ⟨r,e,w,t,live,done⟩ := TemporalNumeric.realized (file_iff.mp ok)
  exact ⟨r,e,w,t,live,executed_iff.mpr done,growth (executed_iff.mpr done)⟩

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ TemporalNumeric.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl file_iff)

theorem pass {src header body : String} {ts : TemporalNumeric.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalNumericComposition
