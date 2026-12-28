import Test262TemporalRecordIteration

/-!
The proof ranges over all heaps with the required intrinsic links.
Instantiate them in one concrete realm with distinct error, function
and prototype identities, preventing vacuous contracts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRecord
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Operand Shared Ready)
open TemporalTypes (Part Bag Global TypeErrorInfo Clean Stored)
open TemporalWrong (Printable)
open TemporalText (Bound Expect)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {w u z : World S} {r : Realm} {e : TypeErrorInfo}
  {s : Site} {i j fn : ObjectId} {f : Family} {xs : Bag} {id : Text} {val : ISO.Reading}
variable {helpers strict : Bool} {p : Program}
open TemporalInfinity (Along Sequence)
open TemporalTypes (Made)

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (p : Program)
    (fn : ObjectId) (w z : World S) :=
  ∃ i u, TemporalInvalid.Setup r w p.binding i u ∧
    Iterations strict r e p i fn u p.inputs z ∧ w.extendsHeap z

def Verified (helpers strict : Bool) (p : Program) :=
  (∃ v, Checked helpers p v) ∧ ∀ (S : Type) (r : Realm) (e : TypeErrorInfo)
    (w : World S) (fn : ObjectId), Global r e p.site w → Clean r w →
      Printable w r fn → ∃ z, Executed strict r e p fn w z

theorem verified (h : check helpers p = true) (strict : Bool) : Verified helpers strict p := by
  obtain ⟨v,ok⟩ := checked h
  refine ⟨⟨v,ok⟩,?_⟩
  intro S r e w fn live clean printer
  obtain ⟨i,u,start,ctx,wu⟩ := TemporalText.bound r w ok.setup
  obtain ⟨z,steps,uz⟩ := iterate strict (live.preserved wu) ctx (clean.preserved wu)
    (printer.later wu) ok
  exact ⟨z,i,u,start,steps,World.append wu uz⟩

open TemporalWrong.Example in
theorem realized (h : Verified helpers strict p) :
    ∃ r e fn, ∃ w z : World Unit, Global r e p.site w ∧ Clean r w ∧
      Printable w r fn ∧ Executed strict r e p fn w z := by
  have live := global p.site .date
  have clean := (library p.site .date).clean
  have printer := TemporalWrong.Example.printable p.site .date
  obtain ⟨_,run⟩ := h.2 Unit _ _ _ _ live clean printer
  exact ⟨_,_,_,_,_,live,clean,printer,run⟩

end JsProof.Test262.TemporalRecord
