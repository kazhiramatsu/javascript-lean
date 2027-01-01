import JSourceRejectErrorSelect
import JSourceRejectResult

/-! Allocate a TypeError with no message on an arbitrary valid heap.
    Its prototype is the pinned TypeError prototype. Its class tag
    is Error. Allocation preserves all previous object entries. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open Typed.Invariant.Script.ErrorSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}


def TypeErrorBox.kind := atom "native_error_type"
def TypeErrorBox.name := units [69,114,114,111,114]
def TypeErrorBox.proto : E .t_value :=
  F.prealloc_native_error_proto_1 F.native_error_type_0
def TypeErrorBox.body := F.object_new_2 TypeErrorBox.proto F.lit9
def TypeErrorBox.raw := newObject (loc 38) TypeErrorBox.name
def TypeErrorBox.outHeap (st : E .t_state) (n : Nat) :=
  insertObject st.val n TypeErrorBox.raw

theorem TypeErrorBox.suffix : ("native_error_type".drop 13).toString = "type" := by
  apply String.toList_inj.mp
  simp

theorem TypeErrorBox.prototype :
    TypeErrorBox.proto.val = loc 38 ∧ F.lit9.val = TypeErrorBox.name ∧
      TypeErrorBox.body.val = TypeErrorBox.raw := by
  have p : TypeErrorBox.proto.val = loc 38 := by
    have builtin : (F.prealloc_native_error_proto_1 F.native_error_type_0).val = loc 38 := by
      change op {} "prealloc_native_error_proto" [op {} "native_error_type" []] = _
      rw [node_eq (xs:=[]) r318 rfl]
      change op {} "prealloc_native_error_proto" [atom "native_error_type"] = _
      rw [compute_eq (v:=pre ("prealloc_native_error_proto_" ++
        ("native_error_type".drop 13).toString)) r406 (single_ok (atom_clean _)) rfl,
        TypeErrorBox.suffix]
      rfl
    change op {} "value_object" [(F.prealloc_native_error_proto_1 F.native_error_type_0).val] = _
    rw [builtin,ptr_node (by simp [loc,T.ok])]
    rfl
  have label : F.lit9.val = TypeErrorBox.name := by rfl'
  refine ⟨p,label,?_⟩
  change op {} "object_new" [TypeErrorBox.proto.val,F.lit9.val] = _
  rw [p,label]
  exact compute_eq r350 (by simp [loc,TypeErrorBox.name,units,T.ok]) rfl

theorem TypeErrorBox.fresh (ok : StateOK st.val) : Fresh st.val TypeErrorBox.raw :=
  Fresh.ordinary ok (.inr ⟨38,rfl,ok.builtin (by decide)⟩) _

theorem TypeErrorBox.allocated (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    (F.object_alloc_2 st TypeErrorBox.body).val =
      pair (Total.Heap.address n) (TypeErrorBox.outHeap st n) := by
  change op {} "object_alloc" [st.val,TypeErrorBox.body.val] = _
  rw [TypeErrorBox.prototype.2.2]
  have clean : TypeErrorBox.raw.ok = true := (TypeErrorBox.fresh ok).live.clean
  apply compute_eq r323 (both_ok ok.clean clean)
  change (heapOps "object_alloc" [st.val,TypeErrorBox.raw] <|> _) = _
  rw [(whereAt.object_alloc TypeErrorBox.raw).1]
  rfl

theorem TypeErrorBox.typed (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    Has (.pair .t_object_loc .t_state)
      (pair (Total.Heap.address n) (TypeErrorBox.outHeap st n)) := by
  rw [←TypeErrorBox.allocated ok whereAt]
  exact (F.object_alloc_2 st TypeErrorBox.body).property

def TypeErrorBox.pointer (ok : StateOK st.val) (whereAt : Allocation st.val n) : E .t_object_loc :=
  ⟨Total.Heap.address n,.first (TypeErrorBox.typed ok whereAt)⟩

def TypeErrorBox.after (ok : StateOK st.val) (whereAt : Allocation st.val n) : E .t_state :=
  ⟨TypeErrorBox.outHeap st n,.second (TypeErrorBox.typed ok whereAt)⟩

theorem TypeErrorBox.written (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    let final := TypeErrorBox.after ok whereAt
    let ptr := TypeErrorBox.pointer ok whereAt
    StateOK final.val ∧ getObj final.val ptr.val = TypeErrorBox.raw ∧
    (∀ k, k ≠ ptr.val → getObj final.val k = getObj st.val k) ∧
    final.val.atN 1 = st.val.atN 1 := by
  obtain ⟨_,_,hit,unchanged,env⟩ := whereAt.object_alloc TypeErrorBox.raw
  exact ⟨ok.insert_object whereAt (TypeErrorBox.fresh ok),hit,unchanged,env⟩

theorem TypeErrorBox.link (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    F.sym42 (TypeErrorBox.pointer ok whereAt) (TypeErrorBox.after ok whereAt) =
      F.object_alloc_2 st TypeErrorBox.body := by
  apply Subtype.ext
  rw [TypeErrorBox.allocated ok whereAt]
  exact node_eq r42 (both_ok (by simp [TypeErrorBox.pointer,Total.Heap.address,loc,T.ok])
    (TypeErrorBox.written ok whereAt).1.clean)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.TypeErrorBox.suffix
#print axioms JsProof.JSCert.Source.TypeErrorBox.prototype
#print axioms JsProof.JSCert.Source.TypeErrorBox.fresh
#print axioms JsProof.JSCert.Source.TypeErrorBox.allocated
#print axioms JsProof.JSCert.Source.TypeErrorBox.typed
#print axioms JsProof.JSCert.Source.TypeErrorBox.written
#print axioms JsProof.JSCert.Source.TypeErrorBox.link
