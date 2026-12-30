import Test262TemporalFieldEventsExtras

/-!
The same receiver, prototype method and result payload survive
all later allocations and the caught TypeError. Instantiate a live
realm to exclude a vacuous proof for either Script mode.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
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

variable {p : Program}

def Executed (strict : Bool) (r : Realm) (e : TypeErrorInfo) (h : Handlers) (p : Program)
    (w t : World S) :=
  ∃ v i j a u m, Evaluation p v ∧ Setup strict r h w p.family p.instanceArg i a ∧
    Available r h a p.family i p.instanceArg ∧ First strict r p i v a j u ∧
    Sequence strict r p u p.extra m ∧ Available r h m p.family i p.instanceArg ∧
    Retry strict r e p i m t ∧ t.internal j = some v ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  ∀ {S : Type} {r e} {w : World S}, Global r e p.site w →
    ∀ h, ∃ t, Executed strict r e h p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨v,ev⟩ := evaluated ok
  intro S r e w global h
  obtain ⟨i,a,setup,avail,wa⟩ := prepare strict r h w ev.source
  have live := global.preserved wa
  obtain ⟨j,u,result,au⟩ := first strict live avail ev
  obtain ⟨m,next,um⟩ := sequence strict (live.preserved au) ev.opts ev.only ev.sources
  have am := World.append au um
  have available := avail.later am
  obtain ⟨t,last,mt⟩ := retry strict (live.preserved am) available ev
  have hold := result.2.2.1.2
  have slot := ((World.append um mt).2 _ _ hold.2.2.1).2
  exact ⟨t,v,i,j,a,u,m,ev,setup,avail,result,next,available,last,
    slot.trans hold.2.2.2.1,World.append wa (World.append am mt)⟩

theorem realized {strict} (h : Verified strict p) (handlers : Handlers) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Executed strict r e handlers p w t := by
  obtain ⟨r,e,w,global⟩ := TemporalTypes.possible p.site
  obtain ⟨t,run⟩ := h global handlers
  exact ⟨r,e,w,t,global,run⟩

end JsProof.Test262.TemporalFieldEvents
