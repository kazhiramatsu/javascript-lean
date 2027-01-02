import FlowTypedCtorObjectPut
import FlowTypedStorageGetter
import FlowTypedStorageCommit
import FlowTypedStorageRead

/-! Observe the same typed representation for all supported byte
encodings. At the end of the view, indexed lookup must return undefined.
Ordinary constructor access still follows the prototype chain. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorObjectComposition
open TypedCtorObject
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.ObjectInput (shared)
open TypedInput (request)
open TypedInputCells (Place)
open TypedStaticGate.Id (typed)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect fetch sequence isolate isolate_iff)
open Flow (Runs)
open GeneratorMeta (V)
variable {p : TypedCtorObject.Program} {s : Source} {e : Element}
  {z : End TypedCtorObject.State} {a : Place} {h t : Memory} {i target : Nat} {v : V}
open Objects.DataViews (Admits Update replay)
open Objects.Assign (indexKey)
open Objects.SpeciesConstructor (ctorKey)
open TypedArrayIndex (Snapshot)
open ByteConversions (atIndex Column)
open TypedStorage (Read read_iff Stored stored_iff Returned returned_iff)
open Objects.TypedArrays.Species (number)

def Observed (h : Memory) (n : Nat) (values : Column) (snap : Snapshot) :=
  (∀ i d, atIndex values i = some d → ∀ call fuel,
    Read call snap h (indexKey i) (.object snap.record.id) fuel (.normal (.primitive d)) h) ∧
  (∀ call fuel, Read call snap h (indexKey n) (.object snap.record.id) fuel (.normal .undef) h) ∧
  (∀ call, Read call snap h ctorKey (.object snap.record.id) h.nodes.length (.normal (.object typed)) h)

theorem observed_iff {n : Nat} {values : Column} {snap : Snapshot} :
    Observed h n values snap ↔ observed h n values snap := by
  constructor
  · rintro ⟨cells,beyond,inherited⟩
    exact ⟨fun i d hit call fuel => read_iff.mp (cells i d hit call fuel),
      fun call fuel => read_iff.mp (beyond call fuel),fun call => read_iff.mp (inherited call)⟩
  · rintro ⟨cells,beyond,inherited⟩
    exact ⟨fun i d hit call fuel => read_iff.mpr (cells i d hit call fuel),
      fun call fuel => read_iff.mpr (beyond call fuel),fun call => read_iff.mpr (inherited call)⟩

def Physical (p : TypedCtorObject.Program) (z : End TypedCtorObject.State)
    (a : Place) (e : Element) :=
  ∀ le, ∃ log, Stored (a.view e) le p.n z.heap.extra.raw (decoded p e) [] log ∧
    Admits Update.word log ∧ ∀ pick, Admits pick log →
      Observed z.heap p.n (decoded p e) ⟨a.view e,le,replay pick log⟩

theorem physical_iff : Physical p z a e ↔ physical p z a e := by
  constructor
  · intro built le
    obtain ⟨log,writes,valid,fetch⟩ := built le
    exact ⟨log,stored_iff.mp writes,valid,fun pick choice => observed_iff.mp (fetch pick choice)⟩
  · intro built le
    obtain ⟨log,writes,valid,fetch⟩ := built le
    exact ⟨log,stored_iff.mpr writes,valid,fun pick choice => observed_iff.mpr (fetch pick choice)⟩

def Executed (p : TypedCtorObject.Program) (z : End TypedCtorObject.State)
    (a : Place) (e : Element) :=
  Constructed p.source e z ∧ TypedArrayWrite.isBig e = p.source.big ∧
  Returned ⟨e,0,some a.count⟩ (a.view e).capacity .length (number p.n) ∧
  Physical p z a e

theorem executed_iff : Executed p z a e ↔ Performed p z a e := by
  rw [Executed,constructed_iff,returned_iff,physical_iff]
  exact ⟨fun ⟨built,family,receiver,reads⟩ =>
    ⟨built,fun _ second => second.unique built,family,receiver,reads⟩,
    fun done => ⟨done.executed,done.family,done.receiver,done.reads⟩⟩

end JsProof.Test262.TypedCtorObjectComposition
