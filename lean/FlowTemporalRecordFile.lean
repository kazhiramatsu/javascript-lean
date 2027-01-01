import FlowTemporalRecordCanonical

/-!
The same proof covers records with and without Temporal helper assertions.
The source checker fixes the helper mode. All compatible realms and
ordinary-object printers must admit a VM execution. The canonical result
and every final world of the older relation coincide in those realms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRecordComposition
open Objects Objects.Temporal TemporalRecord
open TemporalWorld (Code Machine seq seq_iff ensure ensure_iff)
open TemporalInvalid (Site Realm Fixture Attempt Operand Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalInfinity (Sequence)
open GeneratorMeta (V key ascii)
open Values (Text Datum)
open TemporalInvalidComposition (test_step)
open TemporalTextComposition (pick pick_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z y m : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
  {helpers strict : Bool} {p : TemporalRecord.Program} {a : Attempt} {b : Option Fixture}
  {step : TemporalRecord.Step} {answer : ISO.Result} {test : Assertion}

def File (helpers strict : Bool) (p : TemporalRecord.Program) :=
  (∃ v, Checked helpers p v) ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo)
    (w : World S) (fn : ObjectId), Global r e p.site w → Clean r w →
      Printable w r fn → ∃ z, TemporalWorld.Trace (compile strict r e p fn) w () z

theorem file_iff : File helpers strict p ↔ Verified helpers strict p := by
  constructor
  · rintro ⟨h,run⟩
    refine ⟨h,?_⟩
    intro S r e w fn live clean print
    obtain ⟨_,trace⟩ := run S r e w fn live clean print
    exact ⟨_,(execution_iff print).mp trace⟩
  · rintro ⟨h,run⟩
    refine ⟨h,?_⟩
    intro S r e w fn live clean print
    obtain ⟨_,ran⟩ := run S r e w fn live clean print
    exact ⟨_,(execution_iff print).mpr ran⟩

theorem realized (h : File helpers strict p) :
    ∃ r e fn, ∃ w z : World Unit, Global r e p.site w ∧ Clean r w ∧
      Printable w r fn ∧ TemporalWorld.Trace (compile strict r e p fn) w () z ∧
      canonical strict r e p fn w = some z ∧ Executed strict r e p fn w z := by
  obtain ⟨_,_,_,_,_,live,clean,print,ran⟩ := TemporalRecord.realized (file_iff.mp h)
  exact ⟨_,_,_,_,_,live,clean,print,(execution_iff print).mpr ran,
    (canonical_result print).mpr ran,ran⟩

theorem constructed (strict : Bool) (h : check helpers p = true) : File helpers strict p := by
  obtain ⟨v,ok⟩ := checked h
  refine ⟨⟨v,ok⟩,?_⟩
  intro S r e w fn live clean print
  obtain ⟨z,run,_⟩ := total strict live clean print ok
  exact ⟨z,canonical_trace.mp run⟩

def Pass (helpers strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File helpers strict p

theorem pass_iff {effective : String} :
    Pass helpers strict effective ↔ TemporalRecord.Pass helpers strict effective :=
  exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens} {p : TemporalRecord.Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check helpers p = true) (strict : Bool) : Pass helpers strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,constructed strict ok⟩

end JsProof.Test262.TemporalRecordComposition
