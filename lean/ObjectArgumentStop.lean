import ObjectArgumentReads

/-!
The first abrupt completion ends a CreateListFromArrayLike loop.
The normal prefix has exactly as many elements as the offset of the
failing Get. There is no premise on later keys or the target.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.FunctionDispatch.Effects
open ArraySearch (Ops Offset toLength truncate)
open Assign (lengthKey indexKey)

variable {S : Type} {ops : Ops S} {i : ObjectId} {h s t : Heap S}
  {k n budget : Nat} {xs : List Value} {error : Option Value}

private theorem pushed {x : Value} {r : Option (Outcome S (List Value))} :
    r.map (Outcome.map (x :: ·)) = some (failure error,t) ↔
      r = some (failure error,t) := by
  cases r with
  | none => simp
  | some pair =>
    obtain ⟨tag,u⟩ := pair
    cases tag <;> cases error <;> simp [failure,Outcome.map,Completion.map]

theorem walk_next {x : Value} (hit : ops.get h i (indexKey k) = some (.normal x,s)) :
    walk ops i h k (n+1) (budget+1) =
      (walk ops i s (k+1) n budget).map (Outcome.map (x :: ·)) := by
  rw [walk,hit]
  rfl

theorem walk_stop (bad : ops.get h i (indexKey k) = some (failure error,t)) :
    walk ops i h k (n+1) (budget+1) = some (failure error,t) := by
  rw [walk,bad]
  cases error <;> rfl

def Stopped (ops : Ops S) (i : ObjectId) (h : Heap S) (k n budget : Nat)
    (error : Option Value) (t : Heap S) : Prop :=
  ∃ m vs s, m < n ∧ m < budget ∧ PrefixReads ops i h k m vs s ∧
    ops.get s i (indexKey (k+m)) = some (failure error,t)

theorem stopped (ok : walk ops i h k n budget = some (failure error,t)) :
    Stopped ops i h k n budget error t := by
  induction n generalizing h k budget with
  | zero => cases error <;> cases ok
  | succ n ih =>
    cases budget with
    | zero => cases ok
    | succ fuel =>
      cases read : ops.get h i (indexKey k) with
      | none => rw [walk,read] at ok; cases ok
      | some step =>
        obtain ⟨res,u⟩ := step
        cases res with
        | normal v =>
          rw [walk_next read,pushed] at ok
          obtain ⟨m,vs,s,range,room,seen,bad⟩ := ih ok
          rw [Nat.add_right_comm] at bad
          exact ⟨m+1,v::vs,s,Nat.succ_lt_succ range,Nat.succ_lt_succ room,.next read seen,bad⟩
        | typeError =>
          rw [walk_stop (error := none) read] at ok
          cases error <;> cases ok
          exact ⟨0,[],h,Nat.zero_lt_succ _,Nat.zero_lt_succ _,.done,read⟩
        | throwValue e =>
          rw [walk_stop (error := some e) read] at ok
          cases error <;> cases ok
          exact ⟨0,[],h,Nat.zero_lt_succ _,Nat.zero_lt_succ _,.done,read⟩

theorem PrefixReads.stop {m : Nat} (seen : PrefixReads ops i h k m xs s)
    (range : m < n) (room : m < budget)
    (bad : ops.get s i (indexKey (k+m)) = some (failure error,t)) :
    walk ops i h k n budget = some (failure error,t) := by
  induction seen generalizing n budget with
  | done =>
    cases n with
    | zero => cases range
    | succ _ =>
      cases budget with
      | zero => cases room
      | succ _ => exact walk_stop bad
  | @next h k v u n' vs s get rest ih =>
    cases n with
    | zero => cases range
    | succ n =>
      cases budget with
      | zero => cases room
      | succ fuel =>
        rw [walk_next get,pushed]
        apply ih (Nat.lt_of_succ_lt_succ range) (Nat.lt_of_succ_lt_succ room)
        rw [Nat.add_right_comm]
        exact bad

theorem stopped_iff :
    walk ops i h k n budget = some (failure error,t) ↔ Stopped ops i h k n budget error t := by
  refine ⟨stopped,?_⟩
  rintro ⟨m,vs,s,range,room,seen,bad⟩
  exact seen.stop range room bad

end JsProof.Objects.FunctionDispatch.Effects
