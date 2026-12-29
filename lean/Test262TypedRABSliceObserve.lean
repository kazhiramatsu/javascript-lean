import Test262TypedRABSliceSpecies

/-!
An exception requires a successful species creation followed by a failing
source recheck. Normal completion verifies the entire allocated length
and every value, including the suffix untouched by the clipped transfer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open TypedArrays.Window (Refreshed FreshCopy cloneFresh)
open TypedArrays.Transfer (lane)
open TypedRABWindow (Choice Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedRABCallback (Creates creates choose validated)
open TypedRABSpan (Side Effect)
open IteratorResizeSlice (seed Stored)

open TypedArrays.Species (Produced)
open TypedArrays.Window (Invoked reload)
open TypedRABCallback (source home selected)
open TypedSpecies (resultId outputBuffer)

def accepts (r : Region) (a : Span) (s : Buffer) (big : Bool)
    (q : Option (List Datum)) : Bool :=
  match recheck r a s,q with
  | none,none => true
  | some n,some xs => decide (xs.length = a.count) && matchesAt r a n s big 0 xs
  | _,_ => false

def Observed (r : Region) (a : Span) (e : Element) (le : Bool) (b t : Block) :
    Option (List Datum) → Prop
  | none =>
    ∀ d, Produced (factory e a.count t.size) (current r e b) (.size a.count) (home d)
      (.normal (fresh e a.count),selected d) ∧
      Invoked (factory e a.count t.size) (current r e b) a (home d) (.typeError,selected d)
  | some xs =>
    ∃ n, (∀ d, Choice d ∧ Invoked (factory e a.count t.size) (current r e b) a (home d)
        (verdict r a e t (some n),selected d)) ∧
      FreshCopy (r.record e t) (fresh e a.count) a n t.data (output r a n e t).data ∧
      (∀ i, (output r a n e t).data 0 i = t.data 0 i) ∧
      Equal (output r a n e t) le xs

variable {r : Region} {a : Span} {s : Buffer} {e : Element} {le : Bool}
  {b t : Block} {wanted : Option (List Datum)}

theorem room {n : Nat} (size : recheck r a s = some n) :
    r.offset+min a.finish n ≤ s.size ∨ (a.clipped n).count = 0 := by
  unfold recheck at size
  split at size
  · exact .inr (Nat.eq_zero_of_le_zero (Nat.le_trans (a.clipped_count n)
      (Nat.le_of_eq (by assumption))))
  · exact .inl (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _)
      (IteratorResize.room size))

theorem observed (image : Image e le s t)
    (ok : accepts r a s (format e).big wanted = true) (b : Block) :
    Observed r a e le b t wanted := by
  unfold accepts at ok
  cases size : recheck r a s with
  | none =>
    rw [size] at ok
    cases wanted with
    | some => cases ok
    | none =>
      intro d
      have step := invoked image r a b d
      rw [size] at step
      exact ⟨made r e b t _ d,step⟩
  | some n =>
    rw [size] at ok
    cases wanted with
    | none => cases ok
    | some xs =>
      obtain ⟨bound,values⟩ := Bool.and_eq_true_iff.mp ok
      have length := of_decide_eq_true bound
      have copied := copy r a n e t
      refine ⟨n,?_,copied,copied.preserves,?_,?_⟩
      · intro d
        have step := invoked image r a b d
        rw [size] at step
        exact ⟨choose d,step⟩
      · rw [length];exact fresh_length _ _
      · exact compared image (room size) ((Nat.zero_add _).trans length) values
end JsProof.Test262.TypedRABSlice
