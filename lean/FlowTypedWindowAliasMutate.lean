import FlowTypedWindowAliasMeta
import FlowTypedCallbackWriteIndexed
import FlowTypedStorageIndexed

/-! The first write uses the source receiver. The second uses the
shifted view and starts in exactly the store seen through that view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAliasComposition
open TypedWindowAlias
open TypedWindow (op output post rebase)
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Window (Method Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original resultId sourceBuffer)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
open ByteConversions (Column)
open Values (Datum)
variable {e : Element} {f : Factory} {w : Witness} {cut : Span} {m : Method}
  {a : Input} {q : Probe} {le added : Bool} {mem h t : Bytes} {x y : Datum}
  {xs ys zs : Column} {i : Nat}
open TypedCtorNewComposition (expect expect_iff)
open TypedStorage (Indexed indexed_iff)
open TypedArrayWrite (fromView fromHeap Primitive)
open TypedWriteComposition (indexed)
open TypedArrayIndex (Snapshot)

def Store (w : Witness) (le : Bool) (i : Nat) (x : Datum) (h t : Bytes) :=
  let a := Snapshot.mk w le h
  let b := Snapshot.mk w le t
  ∀ (S : Type) (hook : Primitive S) (heap : Objects.Heap S),
    Trace (indexed hook (fromView a) (Objects.Assign.indexKey i) (.primitive x))
      (fromHeap a heap) (.normal true) (fromHeap b heap)

theorem store_iff : Store w le i x h t ↔ Wrote w le i x h t := by
  constructor
  · intro run S hook call heap
    exact TypedWriteComposition.indexed_iff.mp (run S hook heap) call
  · intro ran S hook heap
    exact TypedWriteComposition.indexed_iff.mpr (fun call => ran S hook call heap)

def Reads (w : Witness) (le : Bool) (h : Bytes) (xs : Column) :=
  Trace (expect (w.length = some xs.length)) () () () ∧ Indexed w le h xs

theorem reads_iff : Reads w le h xs ↔ Looked w le h xs := by
  rw [Reads,expect_iff,indexed_iff]
  exact ⟨fun ⟨n,all⟩ => ⟨n,all⟩,fun ok => ⟨ok.size,ok.reads⟩⟩

def Updated (w : Witness) (cut : Span) (le : Bool) (xs : Column) (h : Bytes)
    (x y : Datum) :=
  let dst := cut.alias w resultId
  cut.first = 1 ∧ dst.view.buffer = w.view.buffer ∧
    ∃ middle last, Store w le 1 x h middle ∧ Reads dst le middle ((xs.set 1 x).drop 1) ∧
      Store dst le 1 y middle last ∧ Reads w le last (changes xs x y)

theorem updated_iff : Updated w cut le xs h x y ↔ Mutated w cut le xs h x y := by
  constructor
  · rintro ⟨first,same,middle,last,start,seen,next,done⟩
    exact ⟨first,same,middle,last,store_iff.mp start,reads_iff.mp seen,
      store_iff.mp next,reads_iff.mp done⟩
  · intro ok
    obtain ⟨middle,last,start,seen,next,done⟩ := ok.effects
    exact ⟨ok.first,ok.same,middle,last,store_iff.mpr start,reads_iff.mpr seen,
      store_iff.mpr next,reads_iff.mpr done⟩

end JsProof.Test262.TypedWindowAliasComposition
