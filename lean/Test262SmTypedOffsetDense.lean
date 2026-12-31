import Test262SmTypedOffsetKeys
import Test262SmTypedSortedDigit

/-!
Dense zero-filled views use the same little or big endian value for every Numeric element kind. Build a TypedSort.Filled from any history whose relevant spans are all zero, including one with a preceding store outside the view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedDense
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
open TypedArrays.Species (big)
open SmTypedSeries (cell)
open DataViews (Bytes zeros Span Stores)
open TypedArrayResize (format)
open TypedArrayIndex (converted)
open TypedSort (Filled Named Reordered snap Completes)

theorem keyAt (small : i < 1024) : TypedSearch.KeyProof i := by
  by_cases low : i < 256
  · exact (SmTypedSorted.digit low).1
  exact TypedIndices.key (TypedSortStable.in_window window.valid (Nat.le_of_not_lt low) small)

def blank (n : Nat) := List.replicate n (cell 0)

theorem size (n : Nat) : (blank n).length = n := List.length_replicate

theorem found {x : Datum} (matchAt : atIndex (blank n) i = some x) : x = cell 0 := by
  unfold blank at matchAt
  induction n generalizing i with
  | zero => cases matchAt
  | succ n ih =>
    rw [List.replicate_succ] at matchAt
    cases i with
    | zero => cases matchAt;rfl
    | succ i => exact ih matchAt

structure Numeric (e : Element) : Prop where
  number : big e = false
  allowed : TypedArrayFamily.Family.numeric.contains e = true
  encode : (format e).encode (converted e (cell 0)) = some (0,false)
  decode : (format e).decode 0 = .primitive (cell 0)

theorem numeric (e : Element) (noBig : big e = false) : Numeric e := by
  cases e <;> first | cases noBig | skip
  all_goals exact ⟨rfl,rfl,rfl,rfl⟩

theorem normal (ok : Numeric e) : Normalized e (blank n) (blank n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [blank,List.replicate_succ]
    exact .cons (TypedSortStable.exact (TypedSortStable.lossless ok.allowed) (by decide : 0 < 128)) ih

theorem kept (a : Span) : Stores a 0 zeros zeros := by
  refine ⟨?_,fun _ _ _ => rfl⟩
  intro i _
  rw [DataViews.octet,Nat.zero_div]
  rfl

theorem replicated (w : Witness) (ok : Numeric w.view.element) (le : Bool) (i n : Nat) :
    TypedArrayIndex.Filled w le i (blank n) zeros zeros := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    rw [blank,List.replicate_succ]
    exact .cons ok.encode ok.decode (kept _) (ih _)

theorem zero_read (a : Span) : a.read zeros = 0 :=
  DataViews.pack_zero (bytes:=zeros) (fun _ => rfl) _ _ _

variable {w : Witness} {h : History}

theorem initial (ok : Numeric w.view.element) (small : n ≤ 1024)
    (len : w.length = some n)
    (valid : ∀ u ∈ h, u.Valid)
    (none : ∀ pick, Admits pick h → ∀ i, i < n →
      (region w le i).read (replay pick h) = 0) :
    Filled w le h (blank n) := by
  have names : Named (blank n).length := by
    rw [size]; exact fun _ b => keyAt (Nat.lt_of_lt_of_le b small)
  have eq : w.length = some (blank n).length := by rw [size,len]
  refine ⟨names,eq,valid,fun pick admit => ⟨eq,?_⟩⟩
  intro i x pos S call heap fuel
  have inside := TypedArrayIndex.in_range.mp ⟨x,pos⟩
  have proof := names i inside
  have got := (TypedArrayIndex.present (a:=snap w le h pick) proof.canonical
    (proof.valid _ _ eq inside) heap fuel).2.2 call (.object w.id)
  have read : (snap w le h pick).value i = .primitive x := by
    change (format w.view.element).decode ((region w le i).read (replay pick h)) = _
    rw [size] at inside
    rw [none pick admit i inside,found pos]
    exact ok.decode
  rw [read] at got
  exact got

end JsProof.Test262.SmTypedDense
