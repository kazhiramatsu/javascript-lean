import JSourceDiscardFor
import JSourceAbruptStops
import JSourceSetterJump
import JPreservationLocalDeclList

/-! An abrupt initializer bypasses PutValue and every unvisited declaration. Invert both administrative forms. -/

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

theorem Receiver.Jump.pass_stat {code : E .t_ext_stat} (h : Receiver.Jump raised)
    (clean : code.val.ok = true) (slot : outAt code.val = Concrete.present raised.val)
    (free : Concrete.caught code.val = false) (route : Execution.canPropagate code) :
    Execution.Derives cfg (.stat st cx code raised) := by
  apply Execution.Derives.red_stat_abort
  · apply Subtype.ext
    change op {} "out_of_ext_stat" [code.val] = op {} "Some" [raised.val]
    rw [node_eq r70 (single_ok h.clean)]
    rw [compute_eq (v := outAt code.val) r378 (single_ok clean) rfl]
    exact slot
  · exact h.abort
  · change ¬ op {} "abort_intercepted_stat" [code.val] = yes
    rw [compute_eq (v := flag (Concrete.caught code.val)) r78 (single_ok clean) rfl,free]
    exact fun bad => nomatch bad
  · exact route

theorem ForInit.no_store (jump : Receiver.Jump raised)
    (key : name.val.ok = true) (place : ref.val.ok = true) :
    Exact cfg st cx (F.stat_var_decl_item_2_3 name ref (abnormal .t_value raised)) raised := by
  let code := F.stat_var_decl_item_2_3 name ref (abnormal .t_value raised)
  have shape : code.val = .node "stat_var_decl_item_2"
      [name.val,ref.val,.node "specret_out" [raised.val]] :=
    node_eq (xs := [name.val,ref.val,.node "specret_out" [raised.val]]) r972
      (three_ok key place (by simp [T.ok,jump.clean]))
  refine Switch.rule shape (by decide) (i := .stat_var_decl_item_2) rfl ?_ ?_ ?_
  · refine jump.pass_stat (code := code) (by simp [shape,T.ok,key,place,jump.clean])
      (by rw [shape]; rfl) (by rw [shape]; rfl) ?_
    unfold Execution.canPropagate
    rw [shape]
    rintro (found|found)
    · exact (by decide : ("stat_var_decl_item_2" : String) ≠ "stat_try_1") found.1
    · exact (by decide : ("stat_var_decl_item_2" : String) ≠ "stat_for_5") found.1
  · intro term answer form bypass
    exact Subtype.ext (bypass.selected (by rw [form]; rfl))
  intro term answer form step
  cases step with
  | red_stat_var_decl_item_2 after _ _ _ v =>
    have same := (triple (unwrap r972 form).2).2.2
    change op {} "ret" [after.val,v.val] = _ at same
    rw [compute_eq (v := Window.answer after.val v.val) r486 (node_inputs same) rfl] at same
    exact False.elim ((by decide : ("specret_val" : String) ≠ "specret_out")
      (T.node.inj same).1)

theorem ForInit.no_tail (jump : Receiver.Jump raised) (valid : rest.val.ok = true) :
    Exact cfg st cx (F.stat_var_decl_1_2 raised rest) raised := by
  let code := F.stat_var_decl_1_2 raised rest
  have shape : code.val = .node "stat_var_decl_1" [raised.val,rest.val] :=
    node_eq r969 (both_ok jump.clean valid)
  refine Switch.rule shape (by decide) (i := .stat_var_decl_1) rfl ?_ ?_ ?_
  · refine jump.pass_stat (code := code) (by simp [shape,T.ok,jump.clean,valid])
      (by rw [shape]; rfl) (by rw [shape]; rfl) ?_
    unfold Execution.canPropagate
    rw [shape]
    rintro (found|found)
    · exact (by decide : ("stat_var_decl_1" : String) ≠ "stat_try_1") found.1
    · exact (by decide : ("stat_var_decl_1" : String) ≠ "stat_for_5") found.1
  · intro term answer form bypass
    exact Subtype.ext (bypass.selected (by rw [form]; rfl))
  intro term answer form step
  cases step with
  | red_stat_var_decl_1 after _ _ _ _ value =>
    exact False.elim (Setter.no_return (s := after.val) (r := value.val)
      jump (pair_args (unwrap r969 form).2).1)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.Jump.pass_stat
#print axioms JsProof.JSCert.Source.ForInit.no_store
#print axioms JsProof.JSCert.Source.ForInit.no_tail
