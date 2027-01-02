import JSourceSetterField

/-! Reduce CanPut at the receiver or after inherited property lookup. -/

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

theorem Setter.local_test (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_2" [l.val,key.val,
      answer st.val (readDescriptor (some (.accessor g setter en co)))]) :
    out = F.out_ter_2 st (StringDefine.throwing setter.isSome) := by
  cases Property.at_spec_object_can_put_2 run code (quiet rfl) with
  | red_spec_object_can_put_2_accessor t _ _ _ _ a bit guard =>
    obtain ⟨same,raw⟩ := UniqueGet.returned (triple (unwrap r776 code).2).2.2
    rw [show t = st from Subtype.ext same,guard,Accessor.descriptor a raw,Setter.permission]
  | red_spec_object_can_put_2_data _ _ _ _ _ a =>
    exact (Accessor.no_data a (UniqueGet.returned (triple (unwrap r776 code).2).2.2).2).elim
  | red_spec_object_can_put_2_undef _ t =>
    exact (Property.no_missing (a:=t) (triple (unwrap r776 code).2).2.2).elim

theorem Setter.inherited_test (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_can_put_5" [l.val,
      answer st.val (readDescriptor (some (.accessor g setter en co)))]) :
    out = F.out_ter_2 st (StringDefine.throwing setter.isSome) := by
  cases at_spec_object_can_put_5 run code (quiet rfl) with
  | red_spec_object_can_put_5_undef _ t =>
    have no := (UniqueGet.returned (x:=t.val) (y:=F.full_descriptor_undef_0.val)
      (pair_args (unwrap r778 code).2).2).2
    rw [missing_node] at no
    cases no
  | red_spec_object_can_put_5_data _ _ _ _ a =>
    exact (Accessor.no_data a (UniqueGet.returned (pair_args (unwrap r778 code).2).2).2).elim
  | red_spec_object_can_put_5_accessor _ t _ _ a bit guard =>
    obtain ⟨same,raw⟩ := UniqueGet.returned (pair_args (unwrap r778 code).2).2
    rw [show t = st from Subtype.ext same,guard,Accessor.descriptor a raw,Setter.permission]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.local_test
#print axioms JsProof.JSCert.Source.Setter.inherited_test
