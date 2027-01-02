import JSourceForInitRead

/-! Derive both outcomes for the same loop starting at a source statement. -/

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

theorem Receiver.Jump.ref_pass_stat {code : E .t_ext_stat} (h : Receiver.Jump raised)
    (clean : code.val.ok = true) (slot : outAt code.val = Concrete.present raised.val)
    (free : Concrete.caught code.val = false) :
    Typed.Derives cfg (.stat st cx code raised) := by
  apply Typed.Derives.red_stat_abort
  · apply Subtype.ext
    change op {} "out_of_ext_stat" [code.val] = op {} "Some" [raised.val]
    rw [node_eq r70 (single_ok h.clean)]
    rw [compute_eq (v := outAt code.val) r378 (single_ok clean) rfl]
    exact slot
  · exact h.abort
  · change ¬ op {} "abort_intercepted_stat" [code.val] = yes
    rw [compute_eq (v := flag (Concrete.caught code.val)) r78 (single_ok clean) rfl,free]
    exact fun bad => nomatch bad

theorem ForInit.ref_no_store (jump : Receiver.Jump raised)
    (key : name.val.ok = true) (place : ref.val.ok = true) :
    Typed.Derives cfg (.stat st cx (F.stat_var_decl_item_2_3 name ref (abnormal .t_value raised)) raised) := by
  let code := F.stat_var_decl_item_2_3 name ref (abnormal .t_value raised)
  have shape : code.val = .node "stat_var_decl_item_2"
      [name.val,ref.val,.node "specret_out" [raised.val]] :=
    node_eq (xs := [name.val,ref.val,.node "specret_out" [raised.val]]) r972
      (three_ok key place (by simp [T.ok,jump.clean]))
  exact jump.ref_pass_stat (code := code) (by simp [shape,T.ok,key,place,jump.clean])
      (by rw [shape]; rfl) (by rw [shape]; rfl)

theorem ForInit.ref_no_tail (jump : Receiver.Jump raised) (valid : rest.val.ok = true) :
    Typed.Derives cfg (.stat st cx (F.stat_var_decl_1_2 raised rest) raised) := by
  let code := F.stat_var_decl_1_2 raised rest
  have shape : code.val = .node "stat_var_decl_1" [raised.val,rest.val] :=
    node_eq r969 (both_ok jump.clean valid)
  exact jump.ref_pass_stat (code := code) (by simp [shape,T.ok,jump.clean,valid])
      (by rw [shape]; rfl) (by rw [shape]; rfl)

theorem ForInit.ref_decl (valid : Text.Representable word) (cfg : Input) (strict dot : Bool) :
    Typed.Derives cfg (.stat (Accessor.poisoned valid.1) (Receiver.context 65538 strict)
      (F.stat_var_decl_1 (ForInit.items valid.1 dot F.nil_0)) (Accessor.read_error valid.1)) := by
  have ready := Accessor.final valid.1 Accessor.restricted_live
  have jump : Receiver.Jump (Accessor.read_error valid.1) := Receiver.type_error ready.state ready.alloc
  have binding := ForInit.installed valid.1
  have query := binding.ref_resolution (Receiver.child valid.1 Accessor.restricted_live) cfg strict
  have read := ForInit.ref_read valid cfg strict dot
  exact .red_stat_var_decl_cons _ _ _ _ _ _
    (.red_stat_var_decl_item_some _ _ _ _ _ _ query
      (.red_stat_var_decl_item_1 _ _ _ _ _ _ _ _ read
        (ForInit.ref_no_store jump binding.binding.place.name.clean (binding.binding.place.clean strict))))
    (ForInit.ref_no_tail jump ForInit.no_items.clean)

theorem ForInit.original_ambiguous (valid : Text.Representable word) (cfg : Input)
    (strict dot : Bool) :
    let s := Accessor.poisoned valid.1
    let cx := Receiver.context 65538 strict
    let code := ForInit.program valid.1 dot
    let ready := Accessor.final valid.1 Accessor.restricted_live
    let raised := Accessor.read_error valid.1
    let silent := F.out_ter_2 (TypeErrorBox.after ready.state ready.alloc) F.resvalue_empty_0
    Typed.Derives cfg (.stat s cx code raised) ∧
    Typed.Derives cfg (.stat s cx code silent) ∧
    silent ≠ raised ∧
    (∀ o, Execution.Derives cfg (.stat s cx code o) ↔ o = raised) ∧
    ¬ Execution.Derives cfg (.stat s cx code silent) := by
  intro s cx code ready raised silent
  have init := ForInit.ref_decl valid cfg strict dot
  have jump := Receiver.type_error ready.state ready.alloc
  obtain ⟨exceptional,normal,diff,_⟩ := ForInit.ref_both cfg s cx jump
  have unique : ∀ o, Execution.Derives cfg (.stat s cx code o) ↔ o = raised := by
    intro o
    have image := TypeErrorBox.abrupt ready.state ready.alloc
    exact (ForInit.program_iff valid cfg strict dot o).trans
      ⟨fun eq => Subtype.ext (eq.trans image.symm),fun eq => eq ▸ image⟩
  exact ⟨.red_stat_for_var _ _ _ _ _ _ _ _ _ init exceptional,
    .red_stat_for_var _ _ _ _ _ _ _ _ _ init normal,diff,unique,
    fun h => diff ((unique silent).mp h)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.Jump.ref_pass_stat
#print axioms JsProof.JSCert.Source.ForInit.ref_no_store
#print axioms JsProof.JSCert.Source.ForInit.ref_no_tail
#print axioms JsProof.JSCert.Source.ForInit.ref_decl
#print axioms JsProof.JSCert.Source.ForInit.original_ambiguous
