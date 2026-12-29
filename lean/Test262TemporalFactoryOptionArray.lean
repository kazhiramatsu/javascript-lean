import Test262TemporalFactoryOptionWalk

/-!
Capture the input length once for Array.prototype.forEach. These
literals are dense. At each index exhibit the own descriptor and the
actual read in the current heap, then run the callback to completion.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFactoryOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalOverflow (Item Held Made Backed factoryOK)
open TemporalTypes (Global TypeErrorInfo)
open TemporalStringOption (Expected Clear V)
open Values (Text Number)

variable {S : Type} {w t u z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {q : Trial} {x : Item} {s : Sample} {y : V} {v : Payload} {strict : Bool}
variable {a i n : Nat} {xs : List Item} {ys : List V}
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)

structure Dense (w : World S) (a n i : Nat) (ys : List V) : Prop where
  size : i + ys.length = n
  own : ∀ j y, Arrays.slot (ys.map some) j = some y → ∃ o, w.heap.node a = some o ∧
    o.own (indexKey (i+j)) = some (.data y true true true)

theorem dense (h : TemporalTypes.Literal r w ys a t) (small : ys.length ≤ Arrays.maxLength) :
    Dense t a ys.length 0 ys := by
  obtain ⟨o,literal,rfl,rfl⟩ := h
  obtain ⟨_,node,_,_⟩ := World.push_state w o none
  refine ⟨Nat.zero_add _,?_⟩
  intro j v hit
  refine ⟨o,node,?_⟩
  rw [Nat.zero_add,Arrays.literal_slot literal j (Nat.lt_of_lt_of_le (TemporalTypes.index hit) small),hit]
  rfl

theorem Dense.next (h : Dense w a n i (y::ys)) (ext : w.extendsHeap t) :
    Dense t a n (i+1) ys := by
  refine ⟨?_,?_⟩
  · rw [Nat.add_right_comm]
    exact h.size
  intro j z hit
  obtain ⟨o,node,own⟩ := h.own (j+1) z hit
  refine ⟨o,(ext.2 _ _ node).1,?_⟩
  rw [Nat.add_right_comm,Nat.add_assoc]
  exact own

inductive ForEach (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family) (q : Trial)
    (a n : Nat) : World S → Nat → List Item → World S → Prop where
  | done {w : World S} : ForEach strict r e f q a n w n [] w
  | step {w i y o x u rest t : _} : i < n →
      w.heap.node a = some o → o.own (indexKey i) = some (.data y true true true) →
      Reads w.heap a (indexKey i) y → Run strict r e f q x y w u →
      ForEach strict r e f q a n u (i+1) rest t →
      ForEach strict r e f q a n w i (x::rest) t

theorem visit (strict : Bool) (ctx : Context r e f w) (valid : ValidTrial f q)
    (inputs : Dense w a n i ys) (held : Backed r w xs ys) (ok : xs.all (test f q) = true) :
    ∃ t, ForEach strict r e f q a n w i xs t ∧ w.extendsHeap t := by
  induction xs generalizing w i ys with
  | nil =>
    cases held
    have endIndex : i = n := inputs.size
    rw [endIndex]
    exact ⟨w,.done,World.unchanged _⟩
  | cons x xs ih =>
    cases held with
    | @cons _ y _ tail hy more =>
      rw [List.all_cons,Bool.and_eq_true] at ok
      obtain ⟨o,node,own⟩ := inputs.own 0 y rfl
      obtain ⟨u,body,wu⟩ := run strict ctx hy valid ok.1
      obtain ⟨t,rest,ut⟩ := ih (ctx.later wu) (inputs.next wu) (more.later wu) ok.2
      have bound : i < n := by
        rw [← inputs.size,List.length_cons,Nat.add_succ]
        exact Nat.succ_le_succ (Nat.le_add_right _ _)
      exact ⟨_,.step bound node own (IntrinsicOwn.reads node own) body rest,World.append wu ut⟩

end JsProof.Test262.TemporalFactoryOption
