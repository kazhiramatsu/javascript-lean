import JSourceSetterPermission

/-! An own miss consults the whole chain starting at the immediate
    prototype. Only its first descriptor can supply the setter. -/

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

theorem Setter.follow
    (tail : Inherited.Path st word (addressOf i) (some (.accessor g setter en co)))
    (valid : Text.Valid word) (ptr : l.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_4" [l.val,units word,loc i]) :
    out = F.out_ter_2 st (StringDefine.throwing setter.isSome) := by
  cases at_spec_object_can_put_4 run code (quiet rfl) with
  | red_spec_object_can_put_4_null =>
    have bad := (triple (unwrap r777 code).2).2.2
    rw [null_value] at bad
    cases bad
  | red_spec_object_can_put_4_not_null _ _ addr k proto reply _ query next =>
    obtain ⟨ptrEq,name,parentEq⟩ := triple (unwrap r777 code).2
    have clean : proto.val.ok = true := single_arg
      (show (F.value_object_1 proto).val.ok = true by rw [parentEq]; simp [loc,T.ok])
    rw [Property.receiver clean] at parentEq
    have result := tail.forced valid query (by
      change op {} "spec_object_get_prop" [proto.val,k.val] = _
      rw [name,parentEq]
      exact node_eq r835 (both_ok tail.valid.2 (text_clean word)))
    apply Setter.inherited_test (g:=g) (en:=en) (co:=co) (l:=l) next
    change op {} "spec_object_can_put_5" [addr.val,reply.val] = _
    rw [ptrEq,result]
    exact node_eq r778 (both_ok ptr (by simp [answer,readDescriptor,T.ok,tail.valid.1]))

theorem Setter.miss (head : Inherited.Layer st l word none (some i))
    (tail : Inherited.Path st word (addressOf i) (some (.accessor g setter en co)))
    (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_2" [l.val,units word,getter st.val]) :
    out = F.out_ter_2 st (StringDefine.throwing setter.isSome) := by
  cases Property.at_spec_object_can_put_2 run code (quiet rfl) with
  | red_spec_object_can_put_2_accessor _ _ _ _ _ a =>
    exact (Forced.attr_not_missing (a:=F.attributes_accessor_of_1 a)
      (UniqueGet.returned (triple (unwrap r776 code).2).2.2).2).elim
  | red_spec_object_can_put_2_data _ _ _ _ _ a =>
    exact (Forced.attr_not_missing (a:=F.attributes_data_of_1 a)
      (UniqueGet.returned (triple (unwrap r776 code).2).2.2).2).elim
  | red_spec_object_can_put_2_undef _ t _ addr k _ up probe next =>
    obtain ⟨ptr,name,reply⟩ := triple (unwrap r776 code).2
    have same : t = st := Subtype.ext (read_ret reply).1
    subst t
    have checked : op {} "object_proto" [st.val,addr.val,up.val] = yes := probe
    rw [ptr] at checked
    have result := ((proto _ _ _).mp checked).2.trans head.link.actual
    apply Setter.follow tail valid head.link.pointer next
    change op {} "spec_object_can_put_4" [addr.val,k.val,up.val] = _
    rw [ptr,name,result]
    exact node_eq r777 (three_ok head.link.pointer (text_clean _) tail.valid.2)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.follow
#print axioms JsProof.JSCert.Source.Setter.miss
