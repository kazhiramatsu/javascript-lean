import JModelPrimitiveOwnCollect

/-! The WeakRef branch first loads the inherited method, then checks
the receiver's own descriptor. The guarded probe is required and
cannot be discharged by a missing property. -/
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

def hasOwn (i : ObjectId) (k : Key) : Code Unit Bool :=
  .read fun h => match h.node i with
    | none => .blocked "hasOwnProperty receiver missing"
    | some object => .done (object.own k).isSome

theorem present {obj : Object} (node : h.node i = some obj) :
    Trace (hasOwn i k) h true h ↔ (obj.own k).isSome = true := by
  rw [trace_iff,hasOwn,Flow.Runs.read_iff,node]
  exact Flow.Runs.done_iff.trans (and_iff_left rfl)

def registered : Prop :=
  Properties.Method.mk ["Object","prototype"] "hasOwnProperty" "hasOwnProperty" 1 ∈
    Properties.standard "Object"

structure Taken (s : Site) : Prop where
  site : s = weakSite
  method : registered
  loaded : Found s.path.heap s.path.id (key "hasOwnProperty") 3 (link 15)
  inherited : Received s.path.heap s.path.id (key "hasOwnProperty") (.object 15)
  yes : Trace (hasOwn s.path.id s.field.key) s.path.heap true s.path.heap

theorem loaded : Found weakSite.path.heap weakSite.path.id (key "hasOwnProperty") 3 (link 15) :=
  found.mpr (.parent (o:=instanceSide .weakRef) (j:=3) rfl rfl rfl
    (.own (o:=objectPrototype) rfl rfl))

theorem taken (proof : PrimitiveDescriptor.Verified item) (yes : item.guarded = true) :
    Taken item.site := by
  obtain ⟨tag,method,got,own⟩ := proof.guardedBranch yes
  refine ⟨tag,method,?_,received.mpr got,(present proof.source.node).mpr own⟩
  rw [tag]
  exact loaded

end JsProof.JSCert.Registered.PrimitiveOwn
