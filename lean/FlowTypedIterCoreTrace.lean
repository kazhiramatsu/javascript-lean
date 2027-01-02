import Test262TypedIterCore
import FlowTypedIterationCollect
import FlowTypedStorageIndexed
import FlowTypedWindowLookup

/-! Decode the projected source, then perform next lookups on the
current heap before each request. The stable closed result is available
even if the backing store changes after the last call. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedIterCoreComposition
open TypedIterCore
open TypedArrayIndex (Snapshot)
open IteratorIndexed (initial install base layout)
open StringScripts (World proto getter)
open TypedArrayFamily (Factory)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Iter (Row)
open Flow.Linear (Code effect fetch)
open DataViewFlow (Trace)
variable {p : TypedIterCore.Program} {k : IterKind} {a : Snapshot}
  {e : Element} {f : Factory}
open Flow.TypedIteration (Driver Checked checked_iff remap)
open IteratorObjects (nextKey)

def driver (a : Snapshot) (k : IterKind) :
    Driver StringScripts.State (Objects.Completion Objects.Value) :=
  ⟨effect (TypedIntrinsic.read getter (start initial k).id nextKey 2),
    .normal (.object base.nextId),layout,projected a k,TypedIterCore.bytes a⟩

theorem next_iff (a : Snapshot) (k : IterKind) (h : World) :
    (driver a k).access h = some ((driver a k).method,h) ↔ Next (start initial k).id h :=
  Flow.Linear.runs_iff.symm.trans TypedIntrinsic.read_iff

theorem requests_iff {xs : List Row} {t : IteratorIndexed.Level} :
    Checked (driver a k) (start initial k).active xs t ↔
    Objects.TypedArrays.Iter.Trace (Next (start initial k).id) layout
      (projected a k) (TypedIterCore.bytes a) (start initial k).active xs t :=
  checked_iff.trans ⟨remap (fun h => (next_iff a k h).mp),
    remap (fun h => (next_iff a k h).mpr)⟩

def Seen (a : Snapshot) (k : IterKind) (ys : ByteConversions.Column) (xs : List Row) :=
  let s := start initial k
  TypedStorage.Indexed (projected a k) a.little a.bytes ys ∧
  s.active.heap.node s.id = some (proto base.owner) ∧
  IteratorObjects.accepts s.id (.object s.id) = true ∧
  ∃ t, Checked (driver a k) s.active xs t

theorem seen_iff {xs : List Row} {ys : ByteConversions.Column} :
    Seen a k ys xs ↔ Collected a k ys xs :=
  ⟨fun ⟨r,h,b,t,u⟩ => ⟨TypedStorage.indexed_iff.mp r,h,b,t,requests_iff.mp u⟩,
    fun ⟨r,h,b,t,u⟩ => ⟨TypedStorage.indexed_iff.mpr r,h,b,t,requests_iff.mpr u⟩⟩

end JsProof.Test262.TypedIterCoreComposition
