import FlowTypedInPlaceSurfaceExtra
import FlowTypedReverseRegion
import FlowTypedAnswerBatch

/-! The ordinary heap is passed through every indexed read and write,
including the state reached between writes to opposite endpoints.
Read back the retained properties under every admitted NaN encoding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurfaceComposition
open TypedInPlaceSurface
open TypedArrayFamily (Family Factory Features)
open Objects (Calls Heap Key)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {family : Family} {e : Element} {f : Factory} {le : Bool} {i j n : Nat}
  {s t : Objects.DataViews.History} {w : Witness} {v : Fields} {x : Datum} {xs ys : Column}
open TypedInPlaceSurface.Ordinary (Memory output hook)
open TypedArrayOrdinary (call)
open Objects.Assign (indexKey)
open Objects.TypedArrays.Mirror (upper)
open TypedAnswerComposition (Input made_iff)
open TypedCtorNewComposition (acquire)
open TypedReverseComposition (Entry entry_iff)
open TypedSwapComposition (Reversed reversed_iff)
variable {h : Memory}

def ReadAt (w : Witness) (le : Bool) (s : Objects.DataViews.History) (h : Memory)
    (i : Nat) (x : Datum) :=
  Got ⟨w,le,Objects.DataViews.replay Objects.DataViews.Update.word s⟩ h (indexKey i) x

theorem read_iff : ReadAt w le s h i x ↔ Ordinary.readAt w le s h i x :=
  TypedStorage.read_iff

def state (w : Witness) (s : Objects.DataViews.History) (h : Memory) :
    TypedArrayWrite.State TypedArrayOrdinary.State :=
  ⟨w.capacity,Objects.DataViews.replay Objects.DataViews.Update.word s,h⟩

def WriteAt (w : Witness) (le : Bool) (s : Objects.DataViews.History) (h : Memory)
    (i : Nat) (x : Datum) (t : Objects.DataViews.History) :=
  Trace (TypedWriteComposition.indexed hook ⟨w.id,w.view,le⟩ (indexKey i) (.primitive x))
    (state w s h) (.normal true) (state w t h)

theorem write_at_iff : WriteAt w le s h i x t ↔ Ordinary.setAt w le s h i x t := by
  rw [WriteAt,Trace,Flow.Linear.trace_iff,TypedWriteComposition.indexed_eq hook call]
  exact Iff.rfl

inductive Preserved (w : Witness) (le : Bool) (n : Nat) (h : Memory) :
    Nat → Objects.DataViews.History → Objects.DataViews.History → Prop where
  | stop {s : Objects.DataViews.History} : Preserved w le n h (n/2) s s
  | next {i : Nat} {x y : Datum} {s r t u : Objects.DataViews.History} :
      i < n/2 → ReadAt w le s h i x → ReadAt w le s h (upper n i) y →
      WriteAt w le s h i y r → WriteAt w le r h (upper n i) x t →
      Preserved w le n h (i+1) t u → Preserved w le n h i s u

theorem preserved_iff : Preserved w le n h i s t ↔ Ordinary.Kept w le n h i s t := by
  constructor
  · intro run
    induction run with
    | stop => exact .empty
    | next go a b c d _ tail =>
      exact .more go (read_iff.mp a) (read_iff.mp b)
        (write_at_iff.mp c) (write_at_iff.mp d) tail
  · intro old
    induction old with
    | empty => exact .stop
    | more go a b c d _ tail =>
      exact .next go (read_iff.mpr a) (read_iff.mpr b)
        (write_at_iff.mpr c) (write_at_iff.mpr d) tail

def After (n : Nat) (v : Fields) (i : Nat) (e : Element) (f : Factory) (le : Bool) :=
  let w := focused n e f
  Input (source n) e f le Objects.DataViews.zeros ∧ Entry w ∧ Stored v i ∧
  ∃ t, Reversed w le n n (fun _ => TypedSwaps.zero e) [] t (.object 0) ∧
    Preserved w le n (output v i) 0 [] t ∧ TypedSwaps.Blank t ∧
    ∀ pick, Objects.DataViews.Admits pick t →
      Visible ⟨w,le,Objects.DataViews.replay pick t⟩ v i

theorem returned_iff :
    (Trace (acquire e (source n)) () () () ∧ After n v i e f le) ↔ Returned n v i e f le := by
  constructor
  · rintro ⟨start,filled,entry,props,last,a,b,c,d⟩
    exact ⟨rfl,made_iff.mp ⟨start,filled⟩,entry_iff.mp entry,stored_iff.mp props,
      last,reversed_iff.mp a,preserved_iff.mp b,c,fun p h => visible_iff.mp (d p h)⟩
  · rintro ⟨_,made,entry,props,last,a,b,c,d⟩
    obtain ⟨start,filled⟩ := made_iff.mpr made
    exact ⟨start,filled,entry_iff.mpr entry,stored_iff.mpr props,last,
      reversed_iff.mpr a,preserved_iff.mpr b,c,fun p h => visible_iff.mpr (d p h)⟩

end JsProof.Test262.TypedInPlaceSurfaceComposition
