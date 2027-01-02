import JSourcePreventHeap

/-! The post-state agrees at every other address. Object typing and
    the observed flag are forced by the supplied record. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}

theorem Prevent.other (r : HeapReplay.Ready st l o c m) (ok : StateOK st.val)
    {k : T} (diff : k ≠ l.val) :
    getObj (Prevent.after r).val k = getObj st.val k := by
  rw [Prevent.written]
  obtain ⟨n,a⟩ := ok.allocation
  obtain ⟨objs,env,h⟩ := a.layout
  rw [h]
  have keys := a.objects.1
  rw [h] at keys
  exact getKey_other keys diff _ _

theorem Prevent.flag_iff (r : HeapReplay.Ready st l o c m) :
    holds (F.object_extensible_3 st l b) ↔ b = StringDefine.throwing o.extensible := by
  change op {} "object_extensible" [st.val,l.val,b.val] = yes ↔ _
  have raw : compute {} "object_extensible" [st.val,l.val,b.val] =
      some (Concrete.flag (slot (getObj st.val l.val) "object_extensible_" == b.val)) := rfl
  rw [HeapReplay.holds_iff r337 raw,r.found,T.beq_iff]
  constructor
  · exact fun h => Subtype.ext (h.2.symm.trans (StringDefine.mode_eq _).symm)
  · rintro rfl
    exact ⟨three_ok r.state r.pointer (StringDefine.clean _),(StringDefine.mode_eq _).symm⟩

theorem Prevent.object (ptr : l.val.ok = true) (value : x.val = l.val) :
    F.type_of_1 x = F.type_object_0 := by
  obtain ⟨i,raw⟩ := Stored.typed l.property ptr
  apply Subtype.ext
  change op {} "type_of" [x.val] = op {} "type_object" []
  rw [value,raw]
  exact (compute_eq (v := atom "type_object") r1001 (single_ok (by simp [loc,T.ok])) rfl).trans
    (node_eq (xs := []) r1000 rfl).symm

theorem Prevent.ptr (ok : l.val.ok = true) (image : (F.value_object_1 addr).val = l.val) :
    addr = l := by
  have clean := single_arg (show (op {} "value_object" [addr.val]).ok = true from
    (congrArg T.ok image).trans ok)
  exact Subtype.ext ((Property.receiver clean).symm.trans image)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.other
#print axioms JsProof.JSCert.Source.Prevent.flag_iff
#print axioms JsProof.JSCert.Source.Prevent.object
#print axioms JsProof.JSCert.Source.Prevent.ptr
