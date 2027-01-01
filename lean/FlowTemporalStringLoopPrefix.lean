import Test262TemporalOffsetLoop
import FlowTemporalInvalidArray
import FlowTemporalInvalidCompare

/-!
A for-of loop over an ordinary dense array observes its length on every
pull. A prefix can finish without asking whether the iterator is done.
The suffix uses the same array and the world left by the prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringLoop
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalidComposition (array array_iff array_preserves read_step test_step)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff slot)
open TemporalOffset (Walk ArrayLiteral)
open GeneratorMeta (num)
open Flow (Runs)
variable {S : Type} {w t u v : World S} {r : TemporalInvalid.Realm} {sys : Machine S}
  {a : ObjectId} {i n : Nat} {x : Text} {xs ys : List Text} {f : Text → Code S Unit}
  {step : TemporalOffset.Step S}

def lengthAt (a n : Nat) : Code S Unit := slot a Assign.lengthKey (num n)

def pull (a n i : Nat) (x : Text) : Code S Unit :=
  seq (lengthAt a n) (seq (ensure (decide (i < n))) (slot a (Assign.indexKey i) (.primitive (.text x))))

theorem pull_iff : Runs sys (pull a n i x) w () t ↔
    IntrinsicOwn.Reads w.heap a Assign.lengthKey (num n) ∧ i < n ∧
      IntrinsicOwn.Reads w.heap a (Assign.indexKey i) (.primitive (.text x)) ∧ w = t := by
  rw [pull,lengthAt,read_step,test_step,decide_eq_true_eq,TemporalWorld.checked_iff]

def prefixRun (f : Text → Code S Unit) (a n : Nat) : Nat → List Text → Code S Unit
  | _,[] => .done ()
  | i,x::xs => seq (pull a n i x) (seq (f x) (prefixRun f a n (i+1) xs))

theorem prefix_step : Trace (prefixRun f a n i (x::xs)) w () t ↔
    Trace (pull a n i x) w () w ∧ ∃ u, Trace (f x) w () u ∧ Trace (prefixRun f a n (i+1) xs) u () t := by
  rw [trace_iff,prefixRun,seq_iff]
  constructor
  · rintro ⟨_,got,tail⟩
    obtain ⟨_,_,_,rfl⟩ := pull_iff.mp got
    obtain ⟨_,first,rest⟩ := seq_iff.mp tail
    exact ⟨trace_iff.mpr got,_,trace_iff.mpr first,trace_iff.mpr rest⟩
  · rintro ⟨got,_,first,rest⟩
    exact ⟨_,trace_iff.mp got,seq_iff.mpr ⟨_,trace_iff.mp first,trace_iff.mp rest⟩⟩

theorem prefix_append : Trace (prefixRun f a n i (xs ++ ys)) w () t ↔
    ∃ u, Trace (prefixRun f a n i xs) w () u ∧ Trace (prefixRun f a n (i+xs.length) ys) u () t := by
  induction xs generalizing i w with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    constructor
    · intro tail; exact ⟨_,trace_iff.mpr .done,tail⟩
    · rintro ⟨_,step,tail⟩; cases trace_iff.mp step; exact tail
  | cons x xs ih =>
    have advance : i + (x::xs).length = i+1+xs.length := by
      rw [List.length_cons,Nat.add_assoc,Nat.add_comm 1]
    rw [List.cons_append,advance,prefix_step]
    constructor
    · rintro ⟨got,_,first,tail⟩
      obtain ⟨_,mid,last⟩ := ih.mp tail
      exact ⟨_,prefix_step.mpr ⟨got,_,first,mid⟩,last⟩
    · rintro ⟨_,left,right⟩
      obtain ⟨got,_,first,tail⟩ := prefix_step.mp left
      exact ⟨got,_,first,ih.mpr ⟨_,tail,right⟩⟩

end JsProof.Test262.TemporalStringLoop
