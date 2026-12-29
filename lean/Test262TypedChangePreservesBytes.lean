import ObjectBufferFresh
import Test262TypedChangeRun

/-!
Connect the write history of TypedChange to shared byte memory.
A fresh result never reuses the source object or backing store.
All admissible byte encodings may be chosen independently on each call.
The next call can use the actual updated heap, even when a prior
result is no longer observable from JavaScript.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangePreserves
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open DataViews.Fresh (Confined commit)
open TypedColumn (Writes normalize)
open TypedWith (Image)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedSpan (Every every)
open TypedChange (Action Row Answer Method Opens)
open TypedCtorNew (Source Made)

variable {mem prior : Bytes} {a : Snapshot} {xs ys : Column} {w : Witness}
  {i : Nat} {le : Bool} {before last : History} {r : Row}

theorem confined (writes : Writes w le i xs ys before last)
    (old : Confined w.view.buffer before) : Confined w.view.buffer last := by
  induction writes with
  | nil => exact old
  | cons _ _ _ _ ih =>
    refine ih fun u seen => ?_
    cases seen with
    | head => rfl
    | tail _ m => exact old u m

theorem sameImage (small : xs.length ≤ 10) (ok : Image a xs)
    (same : ∀ i, mem a.record.view.buffer i = a.bytes a.record.view.buffer i) :
    Image {a with bytes := mem} xs := by
  refine ⟨ok.size,TypedSpan.indexed ok.size small ?_⟩
  intro i x hit
  have inside := TypedArrayIndex.in_range.mp ⟨x,hit⟩
  have k := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside small)
  let h : Heap Unit := ⟨[],()⟩
  let call : Calls Unit := fun _ _ _ h => (.typeError,h)
  have access := (TypedArrayIndex.present (a:=a) k.canonical (k.valid _ _ ok.size inside)
    h 0).2.2 call (.object a.record.id)
  have got := Objects.Completion.normal.inj (Prod.mk.inj (Option.some.inj
    (access.symm.trans (ok.cells _ _ hit Unit call h 0)))).1
  refine Eq.trans ?_ got
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  exact fun _ _ => same _

def output (r : Row) (a : Snapshot) := fresh a.record.view.element r.origin.cells.length

def After (r : Row) (a : Snapshot) (log : History) (pick : Encoding) :=
  let w := output r a
  let data := commit a.bytes w.view.buffer pick log
  DataViews.Fresh.Layout a.bytes data w.view.buffer pick log ∧
  Image {a with bytes := data} r.origin.cells ∧
  Image ⟨w,a.little,data⟩ r.expected

structure Preserved (r : Row) (a : Snapshot) : Prop where
  separate : a.record.id ≠ (output r a).id ∧
    a.record.view.buffer ≠ (output r a).view.buffer
  history : ∃ log, Stored a.record.view.element r.origin.cells.length a.little
    r.expected r.expected log ∧ Method r a log ∧ ∀ pick, Admits pick log → After r a log pick

theorem preserved (answer : Answer r a) (small : r.origin.cells.length ≤ 10)
    (read : Image a r.origin.cells) : Preserved r a := by
  obtain ⟨log,stored,method⟩ := answer.complete
  have localWrites := confined stored.writes (fun u h => by cases h)
  refine ⟨answer.different,log,stored,method,fun pick ok => ?_⟩
  have layout := DataViews.Fresh.layout localWrites a.bytes pick
  have bound := Nat.le_trans (Nat.le_of_eq stored.size) small
  have out : Image ⟨output r a,a.little,replay pick log⟩ r.expected :=
    ⟨stored.allocated.size.trans (congrArg some stored.size.symm),stored.reads pick ok⟩
  exact ⟨layout,sameImage small read (layout.unchanged _ answer.different.2),
    sameImage bound out layout.initialized⟩
end JsProof.Test262.TypedChangePreserves
