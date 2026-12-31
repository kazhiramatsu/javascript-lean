import Test262TemporalBinaryDurationRows

/-!
Follow the dense outer array through the final length read. Fresh duration and exception allocations keep all subsequent rows available.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBinaryDuration
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.BinaryDuration (Bag convert Converted Displays smallHead format calculate Balances)
open TemporalInvalid (Realm Site Live)
open TemporalDurationReject (Fields Argument Pristine Prepared ReadAt)
open TemporalDurationLimit (Use)
open TemporalRound (Held Created Point)
open TemporalRelativeType (point)
open TemporalTypes (Available Walk)
open GeneratorMeta (V key ascii)
variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {v x : V} {row : Row} {ys : List Row} {m : Method} {strict : Bool}

def Visit (strict : Bool) (r : Realm) (m : Method) (i : ObjectId) (row : Row) (y : V)
    (w t : World S) :=
  ∃ j x, y = .object j ∧ Destructure w j row x ∧
    Call strict r m i row x w t

theorem visit (strict : Bool) (h : Active r fn i m w) (ready : Unpack r fn w row v)
    (ok : accepts m row = true) :
    ∃ t, Visit strict r m i row v w t ∧ w.extendsHeap t := by
  obtain ⟨x,j,view,prepared,items⟩ := ready
  obtain ⟨t,run,ext⟩ := call strict h prepared ok
  exact ⟨_,⟨j,x,view,destructure (row := row) items,run⟩,ext⟩


theorem Loaded.later {vs} (h : Loaded r fn w ys vs) (ext : w.extendsHeap t) :
    Loaded r fn t ys vs := by
  induction h with
  | nil => exact .nil
  | more first _ ih =>
    obtain ⟨x,j,view,ready,items⟩ := first
    exact .more ⟨x,j,view,ready.later ext,items.later ext⟩ ih

inductive Loop (strict : Bool) (r : Realm) (m : Method) (i a n : Nat) :
    World S → Nat → List Row → List V → World S → Prop where
  | done {z} : IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      Loop strict r m i a n z n [] [] z
  | more {z b c off y rows x xs} :
      IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      off < n → IntrinsicOwn.Reads z.heap a (Assign.indexKey off) x →
      Visit strict r m i y x z b → Loop strict r m i a n b (off+1) rows xs c →
      Loop strict r m i a n z off (y::rows) (x::xs) c

theorem loop (strict : Bool) {vs a n off} (h : Active r fn i m w)
    (items : Available w a n off vs) (loaded : Loaded r fn w ys vs)
    (ok : ys.all (accepts m) = true) :
    ∃ t, Loop strict r m i a n w off ys vs t ∧ w.extendsHeap t := by
  induction ys generalizing vs w off with
  | nil =>
    cases loaded
    have done : off = n := items.1
    rw [done]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons row ys ih =>
    cases loaded with
    | @more _ _ _ xs one rest =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
      obtain ⟨u,head,ext⟩ := visit strict h one ok.1
      obtain ⟨t,tail,more⟩ := ih (h.more ext) (items.next ext) (rest.later ext) ok.2
      have lt : off < n := by
        have size : off + (xs.length+1) = n := items.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.more len lt (get 0 _ rfl) head tail,World.append ext more⟩

end JsProof.Test262.TemporalBinaryDuration
