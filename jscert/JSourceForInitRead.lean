import JSourceForInitAccess

/-! A throwing read completes abnormally in the unmodified typed relation. -/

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

theorem Receiver.Jump.ref_resume (h : Receiver.Jump raised) :
    Typed.Derives cfg (.spec st cx (F.spec_get_value_ref_b_1_1 raised)
      (abnormal .t_value raised)) := by
  have raw : (F.spec_get_value_ref_b_1_1 raised).val =
      .node "spec_get_value_ref_b_1" [raised.val] := node_eq r763 (single_ok h.clean)
  refine .red_spec_abort _ _ _ _ _ ?_ h.abort ?_
  · apply Subtype.ext
    change op {} "out_of_ext_spec" [(F.spec_get_value_ref_b_1_1 raised).val] =
      op {} "Some" [raised.val]
    rw [raw,node_eq r70 (single_ok h.clean)]
    exact compute_eq r377 (single_ok (by simp [T.ok,h.clean])) rfl
  · change ¬ op {} "abort_intercepted_spec" [(F.spec_get_value_ref_b_1_1 raised).val] = yes
    rw [raw,compute_eq (v := no) r77 (single_ok (by simp [T.ok,h.clean])) rfl]
    exact fun h => nomatch h

theorem Receiver.ref_stops (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (ptr : l.val = loc i) (name : key.val = units word) (valid : Text.Representable word)
    (dot : Bool) (h : Receiver.Jump raised)
    (get : Typed.Derives cfg (.expr st (Receiver.context i strict)
      (F.spec_object_get_2 l key) raised)) :
    Typed.Derives cfg (.spec st (Receiver.context i strict)
      (F.spec_expr_get_value_1 (Receiver.access key dot)) (abnormal .t_value raised)) := by
  let env := Receiver.context i strict
  obtain ⟨address,mode⟩ := Receiver.slots state self strict
  let r := F.ref_create_value_3 (F.execution_ctx_this_binding_1 env) key
    (F.execution_ctx_strict_1 env)
  have target := Receiver.ref_access cfg st env address name valid dot
  have shape : r.val = PropertyRef.raw i word strict := PropertyRef.created address name mode
  have same : F.ref_name_1 r = key := Subtype.ext ((PropertyRef.key shape).trans name.symm)
  refine .red_spec_expr_get_value _ _ _ _ _ target
    (.red_spec_expr_get_value_1 _ _ _ _ _ ?_)
  exact .red_spec_ref_get_value_ref_b_has_not_primitive_base l st env r _ _
    (PropertyRef.property shape) (PropertyRef.base shape ptr) (PropertyRef.nonprimitive shape)
    (by rw [same]; exact get) h.ref_resume

theorem ForInit.ref_read (valid : Text.Representable word) (cfg : Input) (strict dot : Bool) :
    Typed.Derives cfg (.spec (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (F.spec_expr_get_value_1 (Receiver.access (HeapReplay.key valid.1) dot))
      (abnormal .t_value (Accessor.read_error valid.1))) := by
  have ready := Accessor.final valid.1 Accessor.restricted_live
  obtain ⟨output,both,image⟩ := (Accessor.denied valid.1 cfg (Receiver.context 65538 strict)).1
  have eq : output = Accessor.read_error valid.1 :=
    Subtype.ext (image.trans (TypeErrorBox.abrupt ready.state ready.alloc).symm)
  subst output
  exact Receiver.ref_stops ready.state (Receiver.child valid.1 Accessor.restricted_live)
    (l:=addressOf 65538) rfl rfl valid dot (Receiver.type_error ready.state ready.alloc) both.reference

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.Jump.ref_resume
#print axioms JsProof.JSCert.Source.Receiver.ref_stops
#print axioms JsProof.JSCert.Source.ForInit.ref_read
