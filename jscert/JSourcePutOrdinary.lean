import JSourcePutDispatch

/-! A reusable result for read-only own data on an ordinary receiver.
    It needs no assumption on the proposed value beyond clean input.
    The object can be non-extensible and may have any prototype. -/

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

open Typed.Invariant.Script.PutSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}

variable {a : T} {mode w enum conf : Bool} {base : Objects.Value}
  {b : E .t_bool} {val : E .t_value} {own : Getter → Prop}
  {can : E .t_out → Prop}


theorem PutAttempt.raw (ok : StateOK st.val) (alloc : Allocation st.val n)
    (ptr : l.val.ok = true) (name : key.val.ok = true) (slots : Property.Methods st l)
    (value : val.val.ok = true)
    (selected : ∀ p, FreshDefine.original cfg st cx l key p ↔
      p.val = answer st.val (.attr (.data base false enum conf))) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key val (StringDefine.throwing mode))
      out) ↔ out = PutAttempt.last ok alloc mode :=
  (PutAttempt.dispatch ok ptr name slots value (StringDefine.clean mode)).trans
    (PutAttempt.refused ok alloc ptr name slots value selected)

theorem PutAttempt.response (ok : StateOK st.val) (alloc : Allocation st.val n)
    (ptr : l.val.ok = true) (name : key.val.ok = true) (slots : Property.Methods st l)
    (value : val.val.ok = true)
    (query : Local.Query cfg st cx .t_full_descriptor
      (.node "spec_object_get_own_prop" [l.val,key.val])
      (answer st.val (.attr (.data base false enum conf)))) :
    Local.Response cfg st cx (.node "spec_object_put" [l.val,key.val,val.val,flag mode])
      (PutAttempt.last ok alloc mode).val := by
  have selected : ∀ p, FreshDefine.original cfg st cx l key p ↔
      p.val = answer st.val (.attr (.data base false enum conf)) :=
    fun _ => query.iff (node_eq r832 (both_ok ptr name))
  have code : (F.spec_object_put_4 l key val (StringDefine.throwing mode)).val =
      .node "spec_object_put" [l.val,key.val,val.val,flag mode] := by
    change op {} "spec_object_put" [l.val,key.val,val.val,(StringDefine.throwing mode).val] = _
    rw [StringDefine.mode_eq]
    exact node_eq r844 (Catch.four_ok ptr name value (by simp [flag,T.ok]))
  constructor
  · exact ⟨_,_,code,rfl,(PutAttempt.raw ok alloc ptr name slots value selected).mpr rfl⟩
  · intro e out run shown
    have eq : e = F.spec_object_put_4 l key val (StringDefine.throwing mode) :=
      Subtype.ext (shown.trans code.symm)
    subst e
    exact congrArg Subtype.val ((PutAttempt.raw ok alloc ptr name slots value selected).mp run)

theorem PutAttempt.ordinary (p : Property.Present st l key (.data base false enum conf))
    (alloc : Allocation st.val n) (slots : Property.Methods st l)
    (value : val.val.ok = true) (mode : Bool) :
    Local.Response cfg st cx (.node "spec_object_put" [l.val,key.val,val.val,flag mode])
      (PutAttempt.last p.state alloc mode).val :=
  PutAttempt.response p.state alloc p.pointer p.name slots value p.own

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.PutAttempt.raw
#print axioms JsProof.JSCert.Source.PutAttempt.response
#print axioms JsProof.JSCert.Source.PutAttempt.ordinary
