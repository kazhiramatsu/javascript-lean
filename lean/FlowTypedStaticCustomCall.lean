import FlowTypedSequenceTransfer
import FlowTypedStaticValuesPorts
import Test262TypedStaticCustom

/-! The custom constructor receives the size requested by the call.
The result's actual capacity is used for validation and element writes,
even when a later call requests a shorter result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustomComposition
open TypedStaticCustom
open TypedStaticValues (State Memory Batch)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element validate)
open Objects.DataViews (History Admits Encoding Update replay zeros)
open TypedArrayStates (target)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (request record)
open Flow.Linear (Code machine effect require require_iff)
open DataViewFlow (Trace)
open GeneratorMeta (key)
open TypedArrayFactoryComposition (followed required build build_iff)
open TypedCtorNewComposition (expect expect_iff)
variable {c : Call} {e : Element} {z : End State} {n : Nat} {b : Batch}
  {family : Family} {short le : Bool} {f : Factory} {start stop : History}
  {task : Epoch} {p : TypedStaticCustom.Program}
open TypedSequencePlans (Transfer transferred_iff)

def port (b : Batch) (capacity : Nat) : Flow.TypedSequence.Port State :=
  {TypedStaticValuesComposition.port b with
    put := TypedStaticValuesComposition.put b.g.big capacity}

theorem models (b : Batch) (n : Nat) (e : Element) (f : Factory) :
    Flow.TypedSequence.Models (port b n) (ops b n e f) :=
  ⟨TypedStaticValuesComposition.size_effect,TypedStaticValuesComposition.create_effect b,
    TypedStaticValuesComposition.put_effect _ _⟩

def Resolved (c : Call) (family : Family) :=
  let h := TypedStaticValues.initial c.input
  let m := c.input.method
  TypedIntrinsic.Read (TypedStaticValues.call (c.batch family)) h c.id (key m.name)
    h.nodes.length (.normal (.object m.id)) h

theorem resolved_iff : Resolved c family ↔ Lookup c family := TypedIntrinsic.trace_iff

def observed (b : Batch) (n : Nat) (short : Bool) (e : Element)
    (f : Factory) (z : End State) : Code Unit Unit :=
  require (TypedArrayWrite.isBig e = b.g.big) <|
    require (TypedStaticCustom.Result short b n z) <|
      expect (validate ((ops b n e f).slots z.heap) ((ops b n e f).load z.heap)
        target = .normal (record n e f))

def Completed (c : Call) (family : Family) (n : Nat) (short : Bool)
    (e : Element) (f : Factory) (le : Bool) (start stop : History) :=
  let b := c.batch family
  ∃ z ys, Resolved c family ∧
    Transfer (port b n) b.context (ops b n e f) (TypedStaticValues.initial c.input)
      (record n e f) le n z ys start stop ∧ Trace (observed b n short e f z) () () ()

theorem completed_iff :
    Completed c family n short e f le start stop ↔
    TypedStaticCustom.Completed c family n short e f le start stop := by
  unfold Completed TypedStaticCustom.Completed
  refine exists_congr fun z => exists_congr fun ys => ?_
  rw [resolved_iff,transferred_iff (models _ _ _ _),observed,required,required,expect_iff]
  exact ⟨fun ⟨access,⟨exec,writes⟩,content,done,valid⟩ =>
    ⟨⟨access,exec,content,done,valid⟩,writes⟩,fun ⟨ok,writes⟩ =>
      ⟨ok.resolved,⟨ok.ran,writes⟩,ok.content,ok.done,ok.checked⟩⟩

theorem short_no_write (ran : Completed c family n true e f le start stop) :
    start = stop ∧ n < c.input.size :=
  TypedStaticCustom.short_no_write (completed_iff.mp ran)

theorem kept (ran : Completed c family n false e f le start stop)
    (pick : Encoding) {i : Nat} (beyond : c.input.size ≤ i) :
    (TypedArrayIndex.Snapshot.mk (record n e f) le (replay pick stop)).value i =
    (TypedArrayIndex.Snapshot.mk (record n e f) le (replay pick start)).value i :=
  TypedStaticCustom.kept (completed_iff.mp ran) pick beyond

end JsProof.Test262.TypedStaticCustomComposition
