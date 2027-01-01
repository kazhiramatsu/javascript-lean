import JSourceReadStore
import JPreservationGlobalInitial

/-! A key licensed by the pinned string profile cannot be inherited
    from either prototype in the port. Compute the actual prototype
    slots and check every entry in both concrete property tables. -/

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

open JsProof.Test262

def StringGet.reserved : Objects.Key → Bool
  | .string word => !StringExotic.available word
  | .symbol _ => false

def StringGet.audit (parent obj : T) : Bool :=
  (slot obj "object_get_own_prop_" == atom "builtin_get_own_prop_default") &&
  (slot obj "object_get_prop_" == atom "builtin_get_prop_default") &&
  (slot obj "object_proto_" == parent) &&
  match obj.atN 0 with
  | .obj o => o.creationOrder.all StringGet.reserved
  | _ => false

theorem StringGet.absent (licensed : StringExotic.available word = true)
    (checked : o.creationOrder.all StringGet.reserved = true) :
    o.own (.string word) = none := by
  cases found : o.own (.string word) with
  | none => rfl
  | some desc =>
    have hit := (o.mem_creationOrder (.string word)).mpr (by rw [found]; rfl)
    have denied := List.all_eq_true.mp checked _ hit
    rw [StringGet.reserved,licensed] at denied
    contradiction

theorem StringGet.vacant {s parent : T} {i : Nat} (licensed : StringExotic.available word = true)
    (audit : StringGet.audit parent (getObj s (loc i)) = true) :
    Vacant s (loc i) word ∧ slot (getObj s (loc i)) "object_proto_" = parent := by
  simp only [StringGet.audit,Bool.and_eq_true,T.beq_iff] at audit
  obtain ⟨⟨⟨own,get⟩,edge⟩,live⟩ := audit
  refine ⟨⟨⟨by simp [loc,T.ok],?_,own⟩,get⟩,edge⟩
  cases h : (getObj s (loc i)).atN 0 <;> rw [h] at live <;>
    first | contradiction | exact ⟨_,rfl,StringGet.absent licensed live⟩

theorem StringGet.stringProto :
    StringGet.audit (loc 61) (getObj initial (loc 70)) = true := by
  decide +kernel

theorem StringGet.objectProto :
    StringGet.audit nullV (getObj initial (loc 61)) = true := by
  decide +kernel

theorem StringGet.Heap.chain (heap : StringGet.Heap st l o str)
    (licensed : StringExotic.available word = true) : ChainMiss st.val word (loc 70) := by
  obtain ⟨one,first⟩ := StringGet.vacant (s:=st.val) (i:=70) (parent:=loc 61) licensed (by
    rw [heap.builtin (by decide)];exact StringGet.stringProto)
  obtain ⟨two,second⟩ := StringGet.vacant (s:=st.val) (i:=61) (parent:=nullV) licensed (by
    rw [heap.builtin (by decide)];exact StringGet.objectProto)
  exact .next one first (.root two second)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.absent
#print axioms JsProof.JSCert.Source.StringGet.vacant
#print axioms JsProof.JSCert.Source.StringGet.stringProto
#print axioms JsProof.JSCert.Source.StringGet.objectProto
#print axioms JsProof.JSCert.Source.StringGet.Heap.chain
