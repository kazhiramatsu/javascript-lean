import FlowIntrinsicSnapshot
import Test262AccessorSurfaceRun

/-! Descriptor allocation and two ordinary reads on the allocated
object. No value read on the holder is used in this branch. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.AccessorEdge
open Objects (Heap ObjectId Object Descriptor Key Calls)
open Test262
open Test262.AccessorSurface
variable {s : Slot} {h t u : Heap Unit} {i j : ObjectId} {k : Key}
open Test262.IntrinsicPlans (Trace trace_iff snapshot_iff read_iff)
open Test262.IntrinsicOwn (Part order contents)

structure Captured (s : Slot) (h : Heap Unit) (j : ObjectId) : Prop where
  created : Trace (IntrinsicPlans.snapshot 1 0 s.key) (initial s) j h
  getter : Trace (IntrinsicPlans.read j Part.getter.key) h (.object 2) h
  setter : Trace (IntrinsicPlans.read j Part.setter.key) h .undef h
  freshHolder : j ≠ 1
  freshMethod : j ≠ 2
  shape : ∃ obj, h.node j = some obj ∧
    obj.creationOrder = (order getterDesc).map Part.key ∧
    (∀ f, obj.own f.key = (contents getterDesc f).map Descriptor.fresh)
  own : s.holder.own s.key = some getterDesc

theorem captured : Snapshot s h j ↔ Captured s h j := by
  have fn : (initial s).node 2 = some s.function := rfl
  have node := (installed s).1
  constructor
  · intro snap
    have made : Trace (IntrinsicPlans.snapshot 1 0 s.key) (initial s) j h :=
      trace_iff.mpr (snapshot_iff.mpr snap.returned)
    exact ⟨made,trace_iff.mpr (read_iff.mpr ⟨snap.getter,rfl⟩),
      trace_iff.mpr (read_iff.mpr ⟨snap.setter,rfl⟩),snap.fresh.distinct node,
      snap.fresh.distinct fn,IntrinsicPlans.fields ⟨_,node,snap.own⟩ made,snap.own⟩
  · intro cap
    have made := trace_iff.mp cap.created
    have hit : IntrinsicOwn.HasSlot (initial s) 1 s.key getterDesc := ⟨_,node,cap.own⟩
    have fresh := (IntrinsicPlans.fresh hit made).1
    exact ⟨snapshot_iff.mp made,fresh,(read_iff.mp (trace_iff.mp cap.getter)).1,
      (read_iff.mp (trace_iff.mp cap.setter)).1,fresh.preserves fn,fresh.preserves node,cap.own⟩

def Acquiring (s : Slot) (h : Heap Unit) :=
  (s.getter = true ∧ ∃ j, Captured s h j) ∨
  (s.getter = false ∧ h = initial s ∧ Trace (IntrinsicPlans.read 1 s.key) h (.object 2) h)

theorem acquiring : Acquired s h ↔ Acquiring s h := by
  constructor
  · rintro (⟨kind,j,snap⟩ | ⟨kind,eq,entry⟩)
    · exact .inl ⟨kind,j,captured.mp snap⟩
    · exact .inr ⟨kind,eq,trace_iff.mpr (read_iff.mpr ⟨entry,rfl⟩)⟩
  · rintro (⟨kind,j,cap⟩ | ⟨kind,eq,entry⟩)
    · exact .inl ⟨kind,j,captured.mpr cap⟩
    · exact .inr ⟨kind,eq,(read_iff.mp (trace_iff.mp entry)).1⟩

end JsProof.JSCert.Registered.AccessorEdge
