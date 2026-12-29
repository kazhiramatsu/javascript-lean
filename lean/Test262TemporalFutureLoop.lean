import Test262TemporalFutureCall

/-!
For-of reads the dense array in order. Length is consulted on every
iteration and once more on exhaustion. Each completed callback leaves
its exception object in the heap seen by the following callback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalFuture
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Ready)
open GeneratorMeta (ascii key V)

open IntrinsicOwn (Reads)
open Assign (indexKey)
open TemporalInfinity (Step Along Sequence)
open TemporalCalendar (Length)

inductive Walk (step : Step S Text) (a n : Nat) :
    World S → Nat → List Text → World S → Prop where
  | done {w} : Length w a n → Walk step a n w n [] w
  | next {w u t k x xs} : Length w a n → k < n →
      Reads w.heap a (indexKey k) (text x) → step x w u →
      Walk step a n u (k+1) xs t → Walk step a n w k (x::xs) t

variable {S : Type} {r : Realm} {p : Program} {w t : World S}
  {step : Step S Text} {xs : List Text} {a n k : Nat}

theorem walk (h : Along step xs w) (items : TemporalTypes.Available w a n k (xs.map text)) :
    ∃ t, Walk step a n w k xs t ∧ w.extendsHeap t := by
  induction xs generalizing w k with
  | nil =>
    have endAt : k = n := items.1
    rw [endAt]
    exact ⟨_,.done (items.2 w (World.unchanged _)).1,World.unchanged _⟩
  | cons x xs ih =>
    rw [List.map_cons] at items
    have below : k < n := by
      have endAt : k + ((xs.map text).length + 1) = n := items.1
      rw [← endAt,Nat.add_succ]
      exact Nat.succ_le_succ (Nat.le_add_right _ _)
    obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
    obtain ⟨u,one,wu⟩ := h x (.head _) _ (World.unchanged _)
    obtain ⟨t,more,ut⟩ := ih (h.tail.later wu) (items.next wu)
    exact ⟨_,.next len below (get 0 (text x) rfl) one more,World.append wu ut⟩

def Body (strict : Bool) (env : CalendarId.Host) (r : Realm) (p : Program) (i : ObjectId)
    (x : Text) (w t : World S) :=
  Sequence (Call strict env r p i x) p.trials w t

theorem body (strict : Bool) (env : CalendarId.Host) {i : ObjectId} (ctx : Context r p i w)
    (ok : Checked p) : Along (Body strict env r p i) calendars w := by
  intro x mem u wu
  have each : Along (Call strict env r p i x) p.trials u :=
    fun a member v uv => call strict env (ctx.preserved (World.append wu uv)) mem (ok.trials a member)
  exact TemporalInfinity.sequenceAt each 0

def Executed (strict : Bool) (env : CalendarId.Host) (r : Realm) (p : Program) (w t : World S) :=
  ∃ j i u z, TemporalTypes.Literal r w (calendars.map text) j u ∧
    Setup r u p.binding i z ∧ Context r p i z ∧
    Walk (Body strict env r p i) j calendars.length z 0 calendars t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (env : CalendarId.Host) (r : Realm) (w : World S),
    Live r p w → ∃ t, Executed strict env r p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have good := checked ok
  refine ⟨good,?_⟩
  intro S env r w live
  have bound : (calendars.map text).length ≤ Arrays.maxLength := by
    rw [List.length_map]; exact small
  obtain ⟨j,u,created,items,wu⟩ := TemporalTypes.literal r w bound
  rw [List.length_map] at items
  obtain ⟨i,z,prepare,ctx,uz⟩ := setup (live.preserved wu) good
  obtain ⟨t,steps,zt⟩ := walk (body strict env ctx good) (items.later uz)
  exact ⟨_,j,i,u,z,created,prepare,ctx,steps,World.append wu (World.append uz zt)⟩

theorem realized {strict : Bool} (h : Verified strict p) (env : CalendarId.Host) :
    ∃ r, ∃ w t : World Unit, Live r p w ∧ Executed strict env r p w t := by
  obtain ⟨_,run⟩ := h.2 Unit env _ _ (Example.live p)
  exact ⟨_,_,_,Example.live p,run⟩

end JsProof.Test262.TemporalFuture
