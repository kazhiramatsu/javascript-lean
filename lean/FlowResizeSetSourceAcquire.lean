import FlowResizeSetSourceCollect
import FlowTypedRABGate

/-! Validate the source before installing the values cursor, then
resolve its inherited next and drain to a temporary dense array. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeSetSource
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Species (big)
open Objects.Resizable (Block)
open Objects.DataViews (Bytes zeros)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResizeEdit (cell pack unpackCells)
open TypedRABSetSource (Row entries dst initial buffer combine offset toIndex)
open ByteConversions (Column)
open Flow.Linear (Code machine fetch fetch_runs require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e d : Element} {fixed le : Bool} {r : Region} {s : Buffer} {b u : Block}
  {h t : Bytes} {a w : Witness} {i : Nat} {x : Option Nat} {xs ys : Row} {vs : Column}
open IteratorResize (iterator Level)
open ResizeAccess (enter enter_iff)
open StringScripts (getter)

def Method :=
  let it := iterator .value
  TypedIntrinsic.Read getter it.active.heap it.id IteratorObjects.nextKey
    it.active.heap.nodes.length (.normal (.object IteratorIndexed.base.nextId)) it.active.heap

theorem method_iff :
    Method ↔ IteratorIndexed.inherited (iterator .value).active (iterator .value).id = true :=
  ⟨fun _ => (IteratorResize.borrowed .value).2.1,
    fun ok => TypedIntrinsic.trace_iff.mpr (IteratorIndexed.method_found ok)⟩

structure Acquired (r : Region) (e : Element) (le : Bool) (b : Block) (vs : Column) : Prop where
  valid : Trace (enter r e b) () (.normal (r.record e b)) ()
  inherited : Method
  loop : Loop r e le b (iterator .value).active 0 vs
  full : ∃ last, Trace (collect r e le b 0 [] vs.length) (iterator .value).active vs last ∧
    last.cursor.source = none

theorem acquired_iff : Acquired r e le b vs ↔ TypedRABSetSource.Acquired r e le b vs := by
  refine ⟨fun acq => ⟨enter_iff.mp acq.valid,method_iff.mp acq.inherited,iterated acq.loop⟩,?_⟩
  intro acq
  have loop := (loop_iff (c:=(iterator .value).active) rfl).mpr acq.loop
  exact ⟨enter_iff.mpr acq.validation,method_iff.mpr acq.inherited,loop,collected loop []⟩

end JsProof.Test262.ResizeSetSource
