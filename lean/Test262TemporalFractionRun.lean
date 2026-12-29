import Test262TemporalFractionInvoke

/-!
The key array is constructed once. Both signs are tested against the
same receiver. Reuse the data-property proof for the array's length
and indices even though every caught exception extends the heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFraction
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Fixture Ready Live)
open GeneratorMeta (ascii key V)
open TemporalTypes (Part durationKeys Clean)

open TemporalInfinity (Sequence ForEach Along nameValue sequenceAt loop)

def callback (strict : Bool) (r : Realm) (p : Program) (i : ObjectId) (k : Part)
    (w t : World S) := Sequence (Attempt strict r p i k) p.signs w t

def Executed (strict : Bool) (r : Realm) (p : Program) (w : World S) :=
  ∃ i u t, TemporalInvalid.Setup r w p.binding i u ∧ Context r p i u ∧
    ForEach r nameValue (callback strict r p i) p.keys u t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (r : Realm) (w : World S), Live r p.site w →
    Clean r w → Executed strict r p w

variable {S : Type} {w t u : World S} {r : Realm} {s : Site} {p : Program}
  {i j : ObjectId} {k : Part} {v : V} {neg : Bool} {strict : Bool}

theorem along (strict : Bool) (ok : Checked p) (h : Context r p i w) :
    Along (callback strict r p i) p.keys w := by
  intro k key u ext
  have all : Along (Attempt strict r p i k) p.signs u := by
    intro neg _ t later
    exact attempt strict neg ok (h.preserved (World.append ext later)) key
  exact sequenceAt all 0

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S r w live clean
  obtain ⟨i,u,init,ctx,ext⟩ := setup live clean h
  obtain ⟨t,steps,done⟩ := loop r true nameValue (along strict h ctx)
    (TemporalDurationReject.small h.size)
  exact ⟨_,_,_,init,ctx,steps,World.append ext done⟩

theorem realized (h : Verified strict p) : ∃ r, ∃ w : World Unit, Executed strict r p w := by
  obtain ⟨r,_,_,w,g,c⟩ := TemporalDurationReject.possible p.site
  exact ⟨_,_,h.2 _ _ w g.site c.object⟩

end JsProof.Test262.TemporalFraction
