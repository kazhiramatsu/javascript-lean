import JSourceForInitBinding

/-! Original typed reference creation for both property access syntaxes. -/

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


open Typed.Invariant.Script
open Switch (Exact direct)
variable {raised : E .t_out} {name : E .t_string} {ref : E .t_ref}
  {head : Local.Item} {rest : Local.Items} {a : T}
  {labs : E (.seq .t_label)} {guard change : E (.opt .t_expr)} {body : E .t_stat}

open Local
variable {k location : T}

theorem Receiver.ref_value (h : Typed.Derives cfg (.expr st cx e (F.out_ter_2 post x))) :
    Typed.Derives cfg (.spec st cx (F.spec_expr_get_value_1 e) (F.ret_2 post x)) :=
  .red_spec_expr_get_value _ _ _ _ _ h
    (.red_spec_expr_get_value_1 _ _ _ _ _ (.red_spec_ref_get_value_value _ _ _))

theorem Receiver.ref_access (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (addr : (F.execution_ctx_this_binding_1 cx).val = loc i)
    (eq : key.val = units word) (valid : Text.Representable word) (dot : Bool) :
    let r := F.ref_create_value_3 (F.execution_ctx_this_binding_1 cx) key
      (F.execution_ctx_strict_1 cx)
    Typed.Derives cfg (.expr st cx (Receiver.access key dot) (F.out_ter_2 st r)) := by
  intro r
  let self := F.execution_ctx_this_binding_1 cx
  let name := F.value_prim_1 (F.prim_string_1 key)
  have base := Receiver.ref_value (Typed.Derives.red_expr_this (cfg := cfg) st cx self rfl)
  have literal : Typed.literalValue (F.literal_string_1 key) = name := by
    apply Subtype.ext
    change op {} "value_prim" [op {} "convert_literal_to_prim" [op {} "literal_string" [key.val]]] = _
    rw [eq,node_eq (k := "literal_string") (xs:=[units word]) r308 (by simp [units,T.ok])]
    exact (Window.Literal.text word valid).convert.trans (PropertyRef.string_value eq).symm
  have arg := Receiver.ref_value (Typed.Derives.red_expr_literal (cfg:=cfg) st cx
    (F.literal_string_1 key) name literal.symm)
  have cast := Typed.Derives.red_spec_to_string_prim (cfg:=cfg) st cx (F.prim_string_1 key) key
    (Subtype.ext (eq.trans (PropertyRef.convert_string (p:=F.prim_string_1 key)
      (PropertyRef.primitive_name (p:=F.prim_string_1 key) (PropertyRef.string_value eq))).symm))
  have done := Typed.Derives.red_expr_access_4 (cfg:=cfg) st st cx self key r rfl
  have converted := Typed.Derives.red_expr_access_3 st st cx self name _ _ cast done
  have checked := Typed.Derives.red_expr_access_2 st st cx self name _ _
    (.red_spec_check_object_coercible_return st cx self (PropertyRef.not_nullish addr)) converted
  have indexed := Typed.Derives.red_expr_access_1 st st cx self _ _ _ arg checked
  have access := Typed.Derives.red_expr_access st cx _ _ _ _ base indexed
  cases dot
  · exact access
  · exact .red_expr_member _ _ _ _ _ access

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.ref_value
#print axioms JsProof.JSCert.Source.Receiver.ref_access
