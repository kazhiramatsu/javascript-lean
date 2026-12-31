import Test262SmTypedPoisonBufferTrap

/-!
Index writes follow Set with the original receiver. This proof retains every named heap property for all callable and primitive hooks, including the installed throwing accessor. The corresponding Get also avoids any ambient handler and returns the actual typed element.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedPoisonBuffer
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId bufferId Layout)
open TypedArrays (Element Witness)
open TypedColumn (Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History replay)
open TypedArrayIndex (Snapshot region)
open SmTypedShell (Ctor roster)
open SmTypedClone (Each each_iff numeric)

open SmTypedDense (Numeric Completed blank)
open SmTypedSeries (cell)
open TypedArrays.Region (Constructed)
open DataViews (Bytes zeros Span Stores toIndex)
open SmTypedAcross (Width Fits)
open SmTypedSet (config live bytesOf)
open FunctionNew (Store deny)
open TypedArrayIndex (Classified fetch)
open Values (Text)
open GeneratorMeta (fn hidden ascii)


open SmTypedSeries (atLog Applied applied)
open TypedArrayWrite (setIndexed fromHeap fromView Primitive)
open Assign (indexKey)

inductive Preserves (w : Witness) (le : Bool) :
    Nat → Column → History → History → Prop where
  | done : Preserves w le i [] s s
  | next : (∀ (S : Type) (h : Heap S) (hook : Primitive S) (call : Calls S),
      setIndexed hook call (fromView (atLog w le s)) (fromHeap (atLog w le s) h)
        (indexKey i) (.primitive d) (.object w.id) =
          some (.normal true,fromHeap (atLog w le u) h)) →
      Preserves w le (i+1) xs u t → Preserves w le i (d::xs) s t

variable {w : Witness} {le : Bool} {s t : History}

theorem protected_writes {xs : Column} (writes : Applied w le i xs s t)
    (fit : i+xs.length ≤ 1024) : Preserves w le i xs s t := by
  induction writes with
  | done => exact .done
  | @cons index _ _ _ _ _ _ put _ ih =>
    rw [List.length_cons,←Nat.add_assoc,Nat.add_right_comm] at fit
    have key := SmTypedDense.keyAt (Nat.le_trans (Nat.le_add_right _ _) fit)
    exact .next (fun S h hook _ => TypedArrayWrite.indexed_iff.mpr
      ⟨_,key.1,.same rfl (put S h hook)⟩) (ih fit)

def Complete (w : Witness) (n : Nat) (le : Bool) (s t : History) :=
  Completed w n le s t ∧ Preserves w le 0 (blank n) s t

theorem held (ok : Completed w n le s t) (small : n ≤ 1024) :
    Complete w n le s t := by
  have run := (TypedSort.Completes.identity ok).2
  have size := run.returned.size
  have short : (blank n).length ≤ 1024 := by rw [SmTypedDense.size];exact small
  exact ⟨ok,protected_writes (applied size (Nat.le_trans short (by decide))
    run.written (Nat.zero_add _ ▸ Nat.le_refl _)) (by rw [Nat.zero_add];exact short)⟩

theorem protected_get (ok : Complete w n le s t) (idx : i < n)
    (pick : Encoding) (yes : Admits pick t) :
    TypedWith.fetches (TypedSort.snap w le t pick) i (cell 0) := by
  have final := ok.1.reads
  have inRange : i < (blank n).length := by rw [SmTypedDense.size]; exact idx
  obtain ⟨x,p⟩ := TypedArrayIndex.in_range.mpr inRange
  cases SmTypedDense.found p
  exact (final.image pick yes).cells _ _ p

end JsProof.Test262.SmTypedPoisonBuffer
