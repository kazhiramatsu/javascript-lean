import Test262TemporalDurationLimitCall

/-!
The table is evaluated in source order. Each fresh pair is then
destructured at the matching outer index. Reads recur in the extended
heap after both successful allocations and caught exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationLimit
open Objects Objects.Temporal
open Values (Text Number)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared)
open TemporalDurationReject (Fields Argument Pristine Prepared Rejected)
open TemporalTypes (Available Literal Walk)

variable {S : Type} {w t u : World S} {r : Realm} {fn i j : ObjectId}
  {arg : Source} {v : V} {row : Row} {ys : List Row}
variable {m : Use} {pos : Option Bool} {strict : Bool}

theorem Loaded.later {vs} (h : Loaded r fn w ys vs) (ext : w.extendsHeap t) :
    Loaded r fn t ys vs := by
  induction h with
  | nil => exact .nil
  | more first _ ih =>
    obtain ⟨x,j,view,ready,items⟩ := first
    exact .more ⟨x,j,view,ready.later ext,items.later ext⟩ ih

inductive Loop (strict : Bool) (r : Realm) (m : Use) (i a n : Nat) :
    World S → Nat → List Row → List V → World S → Prop where
  | done {z} : IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      Loop strict r m i a n z n [] [] z
  | more {z b c off y rows x xs} :
      IntrinsicOwn.Reads z.heap a Assign.lengthKey (.primitive (.number (.ofNat n))) →
      off < n → IntrinsicOwn.Reads z.heap a (Assign.indexKey off) x →
      Visit strict r m i y x z b → Loop strict r m i a n b (off+1) rows xs c →
      Loop strict r m i a n z off (y::rows) (x::xs) c

def invalid (row : Row) := banned row.arg

theorem loop (strict : Bool) {vs a n off} (h : Active r fn i m w)
    (items : Available w a n off vs) (loaded : Loaded r fn w ys vs)
    (bad : ys.all invalid = true) :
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
      rw [List.all_cons,Bool.and_eq_true] at bad
      obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
      obtain ⟨u,head,ext⟩ := visit strict h one bad.1
      obtain ⟨t,tail,more⟩ := ih (h.later ext) (items.next ext) (rest.later ext) bad.2
      have lt : off < n := by
        have size : off + (xs.length+1) = n := items.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.more len lt (get 0 _ rfl) head tail,World.append ext more⟩

end JsProof.Test262.TemporalDurationLimit
