import JSourceDefineSelect
import JSourceReadPaired

/-! Determine the only possible post-state and result after the
    extensibility test succeeds and the own descriptor is absent.
    The receiver need not be a String wrapper. -/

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

open Typed.Invariant.Script.DefineSteps

variable {expr : E .t_ext_expr} {strict : E .t_bool}
variable {entry : Descriptor}

theorem FullDefine.choose_full (entry : Descriptor) :
    let f := HeapReplay.fields entry
    HeapReplay.attribute entry =
      choose (α := E .t_attributes)
        (holds (F.descriptor_is_generic_1 f) ∨ holds (F.descriptor_is_data_1 f))
        (F.attributes_data_of_descriptor_1 f) (F.attributes_accessor_of_descriptor_1 f) := by
  cases entry with
  | data v w e c =>
    intro f
    have positive : holds (F.descriptor_is_data_1 f) := by
      change op {} "descriptor_is_data" [.fields (.full (.data v w e c))] = yes
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    rw [choose,ite_eq_left (.inr positive)]
    apply Subtype.ext
    have convert : (F.attributes_data_of_descriptor_1 f).val = .attr (.data v w e c) := by
      change op {} "attributes_data_of_descriptor" [.fields (.full (.data v w e c))] = _
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    change _ = op {} "attributes_data_of" [(F.attributes_data_of_descriptor_1 f).val]
    rw [convert]
    exact (compute_eq (xs:=[.attr (.data v w e c)]) r100 (single_ok (by simp [T.ok])) rfl).symm
  | accessor g s e c =>
    intro f
    have negative : ¬(holds (F.descriptor_is_generic_1 f) ∨ holds (F.descriptor_is_data_1 f)) := by
      have no1 : (F.descriptor_is_generic_1 f).val = no := by
        change op {} "descriptor_is_generic" [.fields (.full (.accessor g s e c))] = no
        simp only [op,T.ok,List.all_cons,List.all_nil]
        rfl
      have no2 : (F.descriptor_is_data_1 f).val = no := by
        change op {} "descriptor_is_data" [.fields (.full (.accessor g s e c))] = no
        simp only [op,T.ok,List.all_cons,List.all_nil]
        rfl
      rintro (h|h)
      · have bad : no = yes := no1.symm.trans h
        cases bad
      · have bad : no = yes := no2.symm.trans h
        cases bad
    rw [choose,ite_eq_right negative]
    apply Subtype.ext
    have convert : (F.attributes_accessor_of_descriptor_1 f).val = .attr (.accessor g s e c) := by
      change op {} "attributes_accessor_of_descriptor" [.fields (.full (.accessor g s e c))] = _
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    change _ = op {} "attributes_accessor_of" [(F.attributes_accessor_of_descriptor_1 f).val]
    rw [convert]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl

theorem FullDefine.commit (heap : HeapReplay.Ready st l o c m)
    (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_3"
      [l.val,units word,(HeapReplay.fields entry).val,t,missing,yes]) :
    out = F.out_ter_2 (heap.put valid entry) F.true_0 := by
  cases at_spec_object_define_own_prop_3 run code (quiet rfl) with
  | red_spec_object_define_own_prop_3_undef_false =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have eq : op {} "false" [] = yes := h.2.2.2.2.2.1
    rw [compute_eq (v := no) r286 rfl rfl] at eq
    cases eq
  | red_spec_object_define_own_prop_3_undef_true _ _ ptr k fields _ attr after choose store =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have hl : ptr = l := Subtype.ext h.1
    have hk : k = HeapReplay.key valid := Subtype.ext h.2.1
    have hd : fields = HeapReplay.fields entry := Subtype.ext h.2.2.1
    subst fields
    have ha := choose.trans (FullDefine.choose_full entry).symm
    rw [hl,hk,ha] at store
    rw [(heap.set_iff valid entry after).mp store]
  | red_spec_object_define_own_prop_3_includes _ _ _ _ attr _ _ _ _
  | red_spec_object_define_own_prop_3_not_include _ _ _ _ attr _ _ _ _ _ _ =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    exact (Forced.attr_not_missing (a:=attr) h.2.2.2.2.1).elim

theorem FreshDefine.commit (heap : HeapReplay.Ready st l o c m)
    (valid : Text.Valid word)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_3"
      [l.val,units word,(HeapReplay.fields (.fresh v)).val,t,missing,yes]) :
    out = F.out_ter_2 (heap.put valid (.fresh v)) F.true_0 :=
  FullDefine.commit (entry:=.fresh v) heap valid run code

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.FullDefine.choose_full
#print axioms JsProof.JSCert.Source.FullDefine.commit
#print axioms JsProof.JSCert.Source.FreshDefine.commit
