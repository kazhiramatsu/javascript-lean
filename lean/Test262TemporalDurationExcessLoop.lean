import Test262TemporalDurationExcessArray

/-!
Follow the indexed reads and length checks to exhaustion, carrying the allocation of each caught RangeError into the next iteration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationExcess
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects Objects.Temporal
open Values (Number Text)
open Objects.Temporal.DurationExcess
open TemporalInvalid (Realm Site Live MemberLookup Enters Caught)
open TemporalDurationString (Stored Make make_duration)
open TemporalDurationTables (site)
open TemporalTypes (Bag Part Clean durationKeys negateDuration Available)
open TemporalBuiltin (Resolved resolved ValueSlot PrototypeSlot)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (HasSlot)
variable {S : Type} {w t u v z : World S} {i j k l : ObjectId}
  {sub strict : Bool} {a b d : Duration} {x y : Term} {stage : Stage} {r : Realm} {e : Env}

inductive Loop (strict : Bool) (e : Env) (sub : Bool) (array n : Nat) :
    World S → Nat → List Term → List V → World S → Prop where
  | done {last} : IntrinsicOwn.Reads last.heap array Assign.lengthKey (.primitive (.number (.ofNat n))) →
      Loop strict e sub array n last n [] [] last
  | more {start middle last off head id xs vs} :
      IntrinsicOwn.Reads start.heap array Assign.lengthKey (.primitive (.number (.ofNat n))) →
      off < n → IntrinsicOwn.Reads start.heap array (Assign.indexKey off) (.object id) →
      Visit strict e sub start head id middle →
      Loop strict e sub array n middle (off+1) xs vs last →
      Loop strict e sub array n start off (head::xs) (.object id::vs) last

theorem loop (strict : Bool) {array n off vs xs} (h : Context e sub w)
    (items : Available w array n off vs) (loaded : Loaded e sub w xs vs) :
    ∃ t, Loop strict e sub array n w off xs vs t ∧ w.extendsHeap t := by
  induction xs generalizing vs w off with
  | nil =>
    cases loaded
    have done : off = n := items.1
    rw [done]
    exact ⟨_,.done (items.2 _ (World.unchanged _)).1,World.unchanged _⟩
  | cons head xs ih =>
    cases loaded with
    | @cons _ _ _ _ vs slot ok rest =>
      obtain ⟨len,get⟩ := items.2 _ (World.unchanged _)
      obtain ⟨u,one,ext⟩ := visit strict h slot ok
      obtain ⟨t,tail,more⟩ := ih (h.keep ext) (items.next ext) (rest.keep ext)
      have lt : off < n := by
        have size : off + (vs.length+1) = n := items.1
        rw [← size,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.more len lt (get 0 _ rfl) one tail,World.append ext more⟩

def Block (strict : Bool) (e : Env) (sub : Bool) (w : World S) (xs : List Term) (t : World S) :=
  ∃ vs u array v, Created strict e w xs vs u ∧ TemporalTypes.Literal e.base u vs array v ∧
    Loop strict e sub array xs.length v 0 xs vs t

theorem block (strict : Bool) {xs} (ctx : Context e sub w)
    (small : List.length xs ≤ Arrays.maxLength) (ok : xs.all (repeatable sub) = true) :
    ∃ t, Block strict e sub w xs t ∧ w.extendsHeap t := by
  obtain ⟨vs,u,made,loaded,size,wu⟩ := create strict ctx ok
  obtain ⟨array,v,lit,items,uv⟩ := TemporalTypes.literal e.base u (vs := vs) (size.symm ▸ small)
  rw [size] at items
  have ext := World.append wu uv
  obtain ⟨t,body,vt⟩ := loop strict (ctx.keep ext) items (loaded.keep uv)
  exact ⟨_,⟨_,_,_,_,made,lit,body⟩,World.append ext vt⟩

end JsProof.Test262.TemporalDurationExcess
