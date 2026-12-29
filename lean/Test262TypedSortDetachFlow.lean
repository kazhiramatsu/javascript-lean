import Test262TypedSortDetachHook
import Test262TypedSortDetachWrite
import Test262TypedSortPlan

/-!
Validate and read all values before sorting. The user comparator modifies
the backing buffer, so the proof uses only the permutation guarantee of
SortIndexedProperties, without assuming comparator consistency. The
writeback proof quantifies over all such returned permutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column)
open Buffers.Lock (Buffer detach detached_again)
open TypedArrays.Order (Query Allowed)
open TypedArrays.Order.Abort (issue)
open TypedCtorNew (Source Made)
open TypedArrayStates (Layout targetId target)
open TypedSpeciesDestination (zero)
open TypedArraySetup (tracks maximum)

def beginBuffer (n : Nat) (f : Factory) : Buffer :=
  ⟨.array n (if tracks f then some (maximum n f) else none),false⟩

def endBuffer (n : Nat) (f : Factory) : Buffer :=
  ⟨.detached (if tracks f then some (maximum n f) else none),false⟩

def cells (n : Nat) (e : Element) := List.replicate n (zero e)

theorem collected {n : Nat} {e : Element} {f : Factory} {le : Bool} {mem : DataViews.Bytes}
    (made : Made (.count n) e f le mem) (small : n ≤ 10) :
    TypedChange.Gathered (((Source.count n).sample e).snapshot e f le mem) 0 (cells n e) := by
  refine TypedChange.reads ⟨made.physical.length,TypedSpan.indexed made.physical.length ?_ ?_⟩
  · rw [cells,List.length_replicate];exact small
  · intro i x here
    have val := made.physical.initialized.read here
    rw [Nat.zero_add] at val
    exact val

structure Finished (l : Layout) (le : Bool) (x : State)
    (qs : List Query) (ys : Column) (s : State) (ret : V) : Prop where
  compared : Schedule x qs s
  detached : s.data.slots = .detached x.data.slots.limit
  put : ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (fn : Calls S)
    (h : Heap S) (mem : DataViews.Bytes),
    Puts hook fn ⟨targetId,l.view,le⟩ ⟨.detached,mem,h⟩ 0 ys
  same : ret = target

def Run (n : Nat) (e : Element) (f : Factory) (le expected : Bool) :=
  let src := (Source.count n).sample e
  let layout := src.request.layout e f
  let size := src.request.capacity e
  TypedSort.Opens .zero layout size ∧ TypedArraySetup.Detached layout size ∧
    ∃ mem, Made (.count n) e f le mem ∧
      TypedChange.Gathered (src.snapshot e f le mem) 0 (cells n e) ∧
      ∀ qs, Allowed (cells n e) qs → qs ≠ [] →
      ∀ ys, ys.Perm (cells n e) →
      Finished layout le ⟨beginBuffer size f,false⟩ qs ys ⟨endBuffer size f,expected⟩ target

theorem run {n : Nat} {e : Element} {f : Factory} {flags : Features}
    (small : n ≤ 10) (kind : Family.numeric.contains e = true)
    (off : flags.immutable = false) (selected : f ∈ TypedCtorNew.options true flags)
    (le : Bool) : Run n e f le true := by
  have bounded : ((Source.count n).sample e).request.ok e = true := by
    change (decide ((cells n e).length ≤ 4096) && true) = true
    rw [cells,List.length_replicate]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_trans small (by decide)),rfl⟩
  have valid : (Source.count n).valid e = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨bounded,rfl⟩,rfl⟩
  obtain ⟨mem,made⟩ := TypedCtorNew.made valid (fun _ => off) selected le
  refine ⟨TypedSort.opens .zero (TypedArraySetup.in_bounds bounded f),
    TypedArraySetup.detach _ _,mem,made,collected made small,?_⟩
  intro qs _ seen ys perm
  refine ⟨effects rfl seen,rfl,?_,rfl⟩
  exact fun _ hook fn _ _ => writes small rfl kind hook fn perm
end JsProof.Test262.TypedSortDetach
