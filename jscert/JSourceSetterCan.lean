import JSourceSetterPrototype

/-! CanPut is equivalent to a setter being present, for either a
    receiver hit or a hit after any finite number of prototype links. -/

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

theorem Setter.own (head : Inherited.Layer st l word d parent)
    (valid : Text.Valid word) (name : key.val = units word) :
    FreshDefine.original cfg st cx l key p ↔ p = Inherited.reply st d := by
  constructor
  · intro run
    apply Subtype.ext
    rw [Inherited.represents head.link.clean]
    exact head.forced valid run (by
      change op {} "spec_object_get_own_prop" [l.val,key.val] = _
      rw [name]
      exact node_eq r832 (both_ok head.link.pointer (text_clean _)))
  · rintro rfl
    exact (head.local_read valid name cfg cx).execution

theorem Setter.can_put
    (path : Inherited.Path st word l (some (.accessor g setter en co)))
    (ok : StateOK st.val) (slots : Property.Methods st l)
    (valid : Text.Valid word) (name : key.val = units word) :
    PutAttempt.Can cfg st cx l key (FreshDefine.original cfg st cx l key) out ↔
      out = F.out_ter_2 st (StringDefine.throwing setter.isSome) := by
  have method : holds (F.object_method_4 F.object_can_put__0 st l F.builtin_can_put_default_0) :=
    has_method ok path.valid.2 (node_eq (xs:=[]) r328 rfl)
    (node_eq (xs:=[]) r121 rfl) slots.can
  have spelling : key.val.ok = true := by rw [name]; exact text_clean _
  constructor
  · rintro ⟨_,prior,read,step⟩
    cases path with
    | hit head =>
      apply Setter.local_test (g:=g) (en:=en) (co:=co) (key:=key) (l:=l) step
      change op {} "spec_object_can_put_2" [l.val,key.val,prior.val] = _
      rw [(Setter.own head valid name).mp read,Inherited.represents ok.clean]
      exact node_eq r776 (three_ok head.link.pointer spelling (Property.result_ok ok _))
    | next head tail =>
      apply Setter.miss head tail valid step
      change op {} "spec_object_can_put_2" [l.val,key.val,prior.val] = _
      rw [(Setter.own head valid name).mp read,Inherited.represents ok.clean,name]
      exact node_eq r776 (three_ok head.link.pointer (text_clean _) (answer_clean ok))
  · rintro rfl
    cases path with
    | hit head =>
      refine ⟨method,_,(Setter.own head valid name).mpr rfl,?_⟩
      rw [← Accessor.dret ok.clean]
      exact .red_spec_object_can_put_2_accessor st st cx l key _ _
        (Setter.permission g setter en co).symm
    | @next _ id _ head tail =>
      refine ⟨method,_,(Setter.own head valid name).mpr rfl,?_⟩
      have value : (F.value_object_1 (addressOf id)).val = loc id := Property.receiver tail.valid.2
      have edge := head.link.edge (by rw [value];simp [loc,T.ok]) value
      refine .red_spec_object_can_put_2_undef st st cx l key _ _ edge ?_
      refine .red_spec_object_can_put_4_not_null st cx l key _ _ _
        (tail.produce valid name cfg cx).execution ?_
      rw [← Accessor.dret ok.clean]
      exact .red_spec_object_can_put_5_accessor st st cx l _ _
        (Setter.permission g setter en co).symm

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.own
#print axioms JsProof.JSCert.Source.Setter.can_put
