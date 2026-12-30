import Test262TemporalComposeEventsCheck

/-!
Resolve the prototype method on the actual instance, check the
receiver brand, and allocate the new temporal value without changing
the receiver's payload. Inner argument objects are local projections.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalComposeEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (numeric Converted converted computed Resolved resolved accesses
  Fresh)
open TemporalBagEvents.Read (binding clear compare empty bag array)

variable {p : Program}

def Executed (strict : Bool) (r : Realm) (p : Program) (w t : World S) :=
  ∃ v out a i j, Evaluation p v out ∧ New r w p.input i a ∧
    Bound strict p.name (.object i) ∧ a.internal i = some v ∧ MemberLookup r p.site a i ∧
    (∀ args, Enters p.site a i args) ∧ Fresh r out a j t ∧ i ≠ j ∧
    t.internal i = some v ∧ t.internal j = some out ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r} {w : World S}, Live r p.site w → ∃ t, Executed strict r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨v,out,ev⟩ := evaluated ok
  intro S r w live
  obtain ⟨i,a,make,state⟩ := w.created r.prototype (v := v) ev.valid.2.2.2
  have wa := state.2.2.2.2.2.2
  have eq : v.family = p.site.family := ev.valid.2.2.1
  have recv : Ready r a p.site.family i :=
    ⟨v,state.2.2.2.1,eq,state.1,by rw [← eq]; exact state.2.2.1⟩
  obtain ⟨j,t,made,done⟩ := a.created r.prototype (v := out) ev.result.valid
  have at' := done.2.2.2.2.2.2
  have distinct : i ≠ j := by
    intro same
    have free := done.2.1
    rw [← same,state.2.2.1] at free
    cases free
  exact ⟨_,v,out,a,i,j,ev,⟨v,ev.source,ev.valid,make,state⟩,bound _ _ _,state.2.2.2.1,
    recv.method (live.preserved wa) (method p),TemporalInvalid.enters recv,⟨made,done⟩,distinct,
    (at'.2 _ _ state.2.2.1).2.trans state.2.2.2.1,done.2.2.2.1,World.append wa at'⟩

theorem realized {strict} (h : Verified strict p) :
    ∃ r, ∃ w t : World Unit, Live r p.site w ∧ Executed strict r p w t := by
  obtain ⟨r,_,w,global⟩ := TemporalTypes.possible p.site
  obtain ⟨t,run⟩ := h global.site
  exact ⟨r,w,t,global.site,run⟩

end JsProof.Test262.TemporalComposeEvents
