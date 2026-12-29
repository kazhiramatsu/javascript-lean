import Test262MathSumCloseArray

/-!
Stop at the first nonnumber. The theorem applies to any numerical prefix, including opposite infinities and NaN, and any unconsumed suffix. The index after failure is exactly the prefix length plus one. Counting events never invokes ToPrimitive.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSumClose
open JsProof.Values JsProof.Objects
open Assignment.Closing (Hooks Closed close close_iff returnKey)
open IteratorResult (doneKey valueKey)
open MathSum (State Fold box)

open Iteration.Indexed
open ArrayJoin (item)
open Assign (indexKey lengthKey)

def values (xs : List Number) (v : Objects.Value) (tail : List Objects.Value) :=
  xs.map box ++ v::tail

inductive Reached (a : Nat) (bad : Objects.Value) (rest : List Objects.Value) :
    Memory → Nat → State → List Number → Memory → Nat → State → Prop
  | reject : One h a k bad t → MathSum.step k s (input bad) = .close .type →
      Closed (A:=Number) hooks t 3 .typeError (.typeError,t) →
      Window t a (k+1) rest → Reached a bad rest h k s [] t k s
  | collect : One h a k (box x) t → MathSum.Classified x (MathSum.part x) →
      MathSum.step k s (input (box x)) = .advance (k+1) (MathSum.combine s (MathSum.part x)) →
      Reached a bad rest t (k+1) (MathSum.combine s (MathSum.part x)) xs u n z →
      Reached a bad rest h k s (x::xs) u n z

theorem Reached.suffix (trace : Reached a bad rest h k s xs u n z) :
    Preserves h u ∧ Window u a (n+1) rest ∧
      n = k+xs.length ∧ z = MathSum.combine s (MathSum.total xs) := by
  induction trace with
  | reject one _ _ left => exact ⟨one.keeps,left,rfl,(MathSum.combine_right _).symm⟩
  | collect one _ _ _ ih =>
    have exchange (i j : Nat) : i+(j+1) = i+1+j := by rw [Nat.add_assoc,Nat.add_comm 1]
    refine ⟨one.keeps.compose ih.1,ih.2.1,?_,?_⟩
    · rw [List.length_cons,exchange]; exact ih.2.2.1
    · rw [MathSum.total,← MathSum.combine_assoc]; exact ih.2.2.2

variable {h : Memory} {bad : Objects.Value} {a k n : Nat} {xs : List Number}
    {tail : List Objects.Value}

theorem until_invalid (fold : Fold k s xs n z) (room : n < MathSum.limit)
    (arr : Window h a k (values xs bad tail)) (kept : Preserves (realm c) h)
    (wrong : input bad = .other) : ∃ t, Reached a bad tail h k s xs t n z := by
  induction fold generalizing h with
  | nil =>
    obtain ⟨t,one,left⟩ := head arr
    exact ⟨t,.reject one (by rw [wrong]; exact MathSum.invalid room _)
      (absent (kept.compose one.keeps) _) left⟩
  | cons mark update _ ih =>
    obtain ⟨t,one,left⟩ := head arr
    obtain ⟨u,rest⟩ := ih room left (kept.compose one.keeps)
    exact ⟨u,.collect one mark update rest⟩

def launch (c : Counts) (xs : List Number) (bad : Objects.Value) (tail : List Objects.Value) :=
  (realm c).allocate (ArrayJoin.Dense.array id (values xs bad tail))

structure Breaks (c : Counts) (xs : List Number) (bad : Objects.Value) (tail : List Objects.Value) :
    Prop where
  limit : (values xs bad tail).length ≤ Arrays.maxLength
  nonnumber : input bad = .other
  stops : let fresh := launch c xs bad tail
    ∃ t, Reached fresh.1 bad tail fresh.2 0 .minusZero xs t xs.length (MathSum.total xs) ∧
      t.extra = c ∧ Window t fresh.1 (xs.length+1) tail

theorem breaks (c : Counts) (small : (values xs bad tail).length ≤ Arrays.maxLength)
    (wrong : input bad = .other) : Breaks c xs bad tail := by
  have room : xs.length < MathSum.limit := by
    rw [values,List.length_append,List.length_map,List.length_cons,Nat.add_succ] at small
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right _ _)) (Nat.le_trans small (by decide))
  let fresh := launch c xs bad tail
  let o := ArrayJoin.Dense.array id (values xs bad tail)
  have arr : Window fresh.2 fresh.1 0 (values xs bad tail) :=
    dense ((realm c).node_allocate o) small
  have kept := allocate_stable (realm c) o
  obtain ⟨t,trace⟩ := until_invalid (MathSum.folded xs (Nat.le_of_lt room)) room arr kept wrong
  exact ⟨small,wrong,t,trace,(kept.compose trace.suffix.1).counters,trace.suffix.2.1⟩

end JsProof.Test262.MathSumClose
