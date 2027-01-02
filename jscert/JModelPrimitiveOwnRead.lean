import JModelPrimitiveOwnHeap
import JModelArrayLengthVM
import FlowClassOrdinaryBuild
import FlowClassOrdinaryGet

/-! The inherited lookup records both the receiver and the actual
owner of the data slot, with the holder selected by the lookup VM. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.PrimitiveOwn
open Objects (Heap ObjectId Object Key Calls)
open Test262 Test262.PrimitiveSurface
open Test262.PrimitiveHome (key)
open Test262.IntrinsicPlans (Trace Code trace_iff bind_iff equal equal_iff ensure ensure_iff)
variable {p : PrimitiveSurface.Path} {h t : Heap Unit} {s : Site} {i : ObjectId} {k : Key}
  {v : Objects.Value}
open Test262.PrimitiveDescriptor (Expected Program)
open PrimitiveParent (expected Located located value shared slot exists_value)
open AccessorEdge (Probing probing)
variable {item : PrimitiveDescriptor.Program}
open ArrayLengthVM (Run fire dispatched)
open Flow.OrdinaryAccess (get get_iff lookup unchanged fresh)

def Received (h : Heap Unit) (i : ObjectId) (k : Key) (v : Objects.Value) :=
  ∀ call, Run (get (fire call) i k (.object i) 2) h (.normal v,h)

theorem received : Received h i k v ↔
    ∀ call : Calls Unit, Objects.Get call h i k (.object i) 2 (.normal v,h) := by
  apply forall_congr'
  intro call
  rw [Run,Flow.VM.execution_iff,get_iff (dispatched call),← Objects.get_iff]

def Found (h : Heap Unit) (i : ObjectId) (k : Key) (j : ObjectId) (d : Objects.Descriptor) :=
  Trace (Flow.OrdinaryAccess.lookup i k 2) h (some ⟨j,d⟩) h

theorem found {j : ObjectId} {d : Objects.Descriptor} :
    Found h i k j d ↔ Objects.Search h i k 2 (some ⟨j,d⟩) := by
  rw [Found,trace_iff,unchanged,← Objects.search_iff,and_iff_left rfl]

structure Spawned (s : Site) (i : ObjectId) (t : Heap Unit) : Prop where
  allocated : Trace (fresh s.emptyReceiver) s.path.heap i t
  freshId : s.path.heap.node i = none
  installed : t.node i = some s.emptyReceiver
  parent : PrimitiveParent.ParentRead t i (.object s.path.id)
  noShadow : s.emptyReceiver.own s.field.key = none

theorem spawned : Spawned s i t ↔ s.path.heap.allocate s.emptyReceiver = (i,t) := by
  constructor
  · intro created
    have op := trace_iff.mp created.allocated
    rw [fresh,Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at op
    exact Prod.ext op.1 op.2
  · intro allocated
    obtain ⟨_,_⟩ := Prod.mk.inj allocated
    subst i t
    have node := s.path.heap.node_allocate s.emptyReceiver
    exact ⟨trace_iff.mpr (.read (.write .done)),s.path.heap.allocate_fresh s.emptyReceiver,node,
      PrimitiveParent.parentRead.mpr ⟨_,node,rfl⟩,rfl⟩

end JsProof.JSCert.Registered.PrimitiveOwn
