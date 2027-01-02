import JSourceSetterInvoke

/-! The ordinary receiver has either no own property or the same
    accessor. In both cases the second lookup resolves to the same method. -/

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

open Typed.Invariant.Script.AddSteps
variable {g setter parent : Option Nat} {en co : Bool}
  {expr : E .t_ext_expr} {b : E .t_bool} {n : Nat} {d : Option Descriptor}
  {k : E .t_string} {p : Getter}

theorem Setter.local_shape
    (path : Inherited.Path st word l (some desc)) :
    ∃ d parent, Inherited.Layer st l word d parent ∧ (d = none ∨ d = some desc) := by
  cases path with
  | hit head => exact ⟨_,_,head,.inr rfl⟩
  | next head _ => exact ⟨_,_,head,.inl rfl⟩

theorem Setter.three
    (path : Inherited.Path st word l (some (.accessor g (some i) en co)))
    (ok : StateOK st.val) (valid : Text.Valid word) (name : key.val = units word)
    (value : x.val.ok = true) (flag_ok : b.val.ok = true)
    (own : d = none ∨ d = some (.accessor g (some i) en co))
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_3"
      [l.val,l.val,key.val,x.val,b.val,answer st.val (readDescriptor d)]) :
    Setter.Invoke cfg st cx i l x out := by
  cases Property.at_spec_object_put_3 run code (quiet rfl) with
  | red_spec_object_put_3_data_object _ _ _ _ _ _ _ _ a =>
    have ret := (UniqueGet.returned (six (unwrap r847 code).2).2.2.2.2.2).2
    rcases own with rfl | rfl
    · exact (Forced.attr_not_missing (a:=F.attributes_data_of_1 a) ret).elim
    · exact (Accessor.no_data a ret).elim
  | red_spec_object_put_3_data_prim _ _ _ prim =>
    exact (Property.not_primitive path.valid.2 prim (six (unwrap r847 code).2).1).elim
  | red_spec_object_put_3_not_data _ t _ recv addr k item bit _ prior _ d _ query next =>
    obtain ⟨thisEq,ptr,keyEq,xEq,bitEq,ret⟩ := six (unwrap r847 code).2
    have same : t = st := Subtype.ext (Forced.returned (s:=t.val) (x:=d.val) ret).1
    have hl : addr = l := Subtype.ext ptr
    have hk : k = key := Subtype.ext keyEq
    subst t addr k
    have found := path.forced valid query (by
      change op {} "spec_object_get_prop" [l.val,key.val] = _
      rw [name]
      exact node_eq r835 (both_ok path.valid.2 (text_clean _)))
    apply Setter.four (g:=g) (en:=en) (co:=co) (key:=key) (b:=b) path.valid.2 next
    change op {} "spec_object_put_4" [recv.val,l.val,key.val,item.val,bit.val,prior.val] = _
    rw [thisEq,xEq,bitEq,found]
    exact node_eq r848 (Property.six_ok path.valid.2 path.valid.2
      (by rw [name];exact text_clean _) value flag_ok (Property.result_ok ok _))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.local_shape
#print axioms JsProof.JSCert.Source.Setter.three
