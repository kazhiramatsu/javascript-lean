import Test262TypedChangeRun

/-!
ECMA-262 2025 §23.2.3.29. Read through every index before sorting,
then emit a forward write trace on the original typed witness. The key
certificate and physical traces are independent of any fixed size cutoff.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedColumn (Built witness ready)
open TypedChange (Gathered)
open TypedArrayIndex (Sample)
open ArraySort (Keyer SortKey)
open TypedArrays.Order (order)
open TypedArrays.Species (big)
def Named (n : Nat) := ∀ i, i < n → TypedSearch.KeyProof i

theorem named {n : Nat} (small : n ≤ 10) : Named n :=
  fun _ i => TypedSearch.key_proof (Nat.lt_of_lt_of_le i small)

def snap (w : Witness) (le : Bool) (h : History) (pick : Encoding) : Snapshot :=
  ⟨w,le,replay pick h⟩

structure Filled (w : Witness) (le : Bool) (h : History) (xs : Column) : Prop where
  names : Named xs.length
  size : w.length = some xs.length
  valid : ∀ u ∈ h, u.Valid
  image : ∀ pick, Admits pick h → Image (snap w le h pick) xs

structure Reordered (w : Witness) (le : Bool) (k : Keyer) (xs ys : Column) (s t : History) :
    Prop where
  earlier : Filled w le s xs
  collected : ∀ pick, Admits pick t → Gathered (snap w le s pick) 0 xs
  permutation : InOrder k xs ys
  written : Writes w le 0 ys ys s t
  returned : Filled w le t ys
  admissible : Admits Update.word t

variable {w : Witness} {le : Bool} {k : Keyer} {xs ys zs : Column} {s t : History}

theorem filled (keys : Named ys.length) (size : w.length = some ys.length)
    (valid : ∀ u ∈ s, u.Valid) (done : Writes w le 0 xs ys s t) :
    Filled w le t ys := by
  refine ⟨keys,size,done.valid valid,fun pick allowed => ⟨size,?_⟩⟩
  intro i x here S call h fuel
  have inside := TypedArrayIndex.in_range.mp ⟨x,here⟩
  have proof := keys i inside
  have got := (TypedArrayIndex.present (a:=snap w le t pick)
    proof.canonical (proof.valid _ _ size inside) h fuel).2.2 call (.object w.id)
  have val : (snap w le t pick).value i = .primitive x := by
    have read := done.read allowed here
    rw [Nat.zero_add] at read
    exact read
  rw [val] at got
  exact got

theorem reorder (prior : Filled w le s xs)
    (sorted : InOrder k xs ys) (exact : Normalized w.view.element ys ys) :
    ∃ t, Reordered w le k xs ys s t := by
  obtain ⟨t,stored⟩ := exact.written (w:=w) le 0 s
  have done := filled (w:=w) (by rw [sorted.length];exact prior.names)
    (by rw [sorted.length];exact prior.size) prior.valid stored
  refine ⟨t,prior,?_,sorted,stored,done,DataViews.canonical done.valid⟩
  intro pick allowed
  exact TypedChange.reads (prior.image pick (fun u hit => allowed u (stored.extends hit)))

theorem Reordered.unchanged_length (run : Reordered w le k xs ys s t) : ys.length = xs.length :=
  run.permutation.length

theorem Reordered.stable {last : History} (left : Reordered w le k xs ys s t)
    (right : Reordered w le k xs zs s last) : ys = zs :=
  left.permutation.unique right.permutation
end JsProof.Test262.TypedSort
