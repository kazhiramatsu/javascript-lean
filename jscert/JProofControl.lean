import JRoute0
import JRoute1
import JRoute2
import JRoute3
import JRoute4
import JRoute5
import JValid
import JSyntaxProof
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
open Values Objects
theorem total_sym36 (x0 : E .t_int) (h0 : x0.val.ok = true) : Safe (@F.sym36 x0) := by
  apply safe
  apply calcOp (k:="%Z") (xs:=[x0.val]) r36 (by simp [h0])
  exact h0
theorem total_sym37 (x0 : E .t_string) (h0 : x0.val.ok = true) : Safe (@F.sym37 x0) := by
  apply safe
  apply calcOp (k:="%string") (xs:=[x0.val]) r37 (by simp [h0])
  exact h0
theorem total_sym38 {a : Ty} (x0 : E (.seq a)) (x1 : E a) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.sym38 a x0 x1) := by
  apply safe
  apply calcOp (k:="&") (xs:=[x0.val, x1.val]) r38 (by simp [h0, h1])
  change (ls (x0.val.args ++ [x1.val])).ok = true
  simp [ls,T.ok,goodArgs h0,h1]
theorem total_sym39 (x0 : E .t_bool) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.sym39 x0 x1) := by
  apply safe
  apply calcOp (k:="&&") (xs:=[x0.val, x1.val]) r39 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_sym1019 (x0 : E .t_bool) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.sym1019 x0 x1) := by
  apply safe
  apply calcOp (k:="||") (xs:=[x0.val, x1.val]) r1019 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_sym41 {a : Ty} (x0 : E (.seq a)) (x1 : E (.seq a)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : List T) (e0 : x0.val = ls u0) (u1 : List T) (e1 : x1.val = ls u1) : Safe (@F.sym41 a x0 x1) := by
  apply safe
  apply calcOp (k:="++") (xs:=[x0.val, x1.val]) r41 (by simp [h0, h1])
  rw [e0, e1]
  rw [e0] at h0; rw [e1] at h1
  change (ls (u0 ++ u1)).ok = true
  simp only [ls,T.ok,List.all_append] at *
  rw [h0,h1]; rfl
theorem total_LibList_append_2 {a : Ty} (x0 : E (.seq a)) (x1 : E (.seq a)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u0 : List T) (e0 : x0.val = ls u0) (u1 : List T) (e1 : x1.val = ls u1) : Safe (@F.LibList_append_2 a x0 x1) := by
  apply safe
  apply calcOp (k:="LibList.append") (xs:=[x0.val, x1.val]) r67 (by simp [h0, h1])
  rw [e0, e1]
  rw [e0] at h0; rw [e1] at h1
  change (ls (u0 ++ u1)).ok = true
  simp only [ls,T.ok,List.all_append] at *
  rw [h0,h1]; rfl
theorem total_Forall_2 {a : Ty} (x0 : E (.predicate a)) (x1 : E (.seq a)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (p : T) (e0 : x0.val = .node "eqSection" [p]) : Safe (@F.Forall_2 a x0 x1) := by
  apply safe
  apply calcOp (k:="Forall") (xs:=[x0.val, x1.val]) r54 (by simp [h0, h1])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_Mem_2 {a : Ty} (x0 : E a) (x1 : E (.seq a)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.Mem_2 a x0 x1) := by
  apply safe
  apply calcOp (k:="Mem") (xs:=[x0.val, x1.val]) r68 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ZNth_3 {a : Ty} (x0 : E .t_int) (x1 : E (.seq a)) (x2 : E a) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (u0 : Int) (e0 : x0.val = .z u0) : Safe (@F.ZNth_3 a x0 x1 x2) := by
  apply safe
  apply calcOp (k:="ZNth") (xs:=[x0.val, x1.val, x2.val]) r73 (by simp [h0, h1, h2])
  rw [e0]
  change (T.val _).ok = true
  simp [T.ok]
theorem total_abort_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.abort_1 x0) := by
  apply safe
  apply calcOp (k:="abort") (xs:=[x0.val]) r74 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_abrupt_res_1 (x0 : E .t_res) (h0 : x0.val.ok = true) : Safe (@F.abrupt_res_1 x0) := by
  apply safe
  apply calcOp (k:="abrupt_res") (xs:=[x0.val]) r79 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_arguments_first_and_rest_2 (x0 : E (.seq .t_value)) (x1 : E (.pair .t_value (.seq .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.arguments_first_and_rest_2 x0 x1) := by
  apply safe
  apply calcOp (k:="arguments_first_and_rest") (xs:=[x0.val, x1.val]) r84 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_arguments_from_2 (x0 : E (.seq .t_value)) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.arguments_from_2 x0 x1) := by
  apply safe
  apply calcOp (k:="arguments_from") (xs:=[x0.val, x1.val]) r85 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_bitwise_op_2 (x0 : E .t_binary_op) (x1 : E .t_bits) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.bitwise_op_2 x0 x1) := by
  apply safe
  apply calcOp (k:="bitwise_op") (xs:=[x0.val, x1.val]) r120 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_dret_2 (x0 : E .t_state) (x1 : E .t_full_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.dret_2 x0 x1) := by
  apply safe
  apply calcOp (k:="dret") (xs:=[x0.val, x1.val]) r175 (by simp [h0, h1])
  change (T.node "specret_val" [x0.val,x1.val]).ok = true
  simp [T.ok,h0,h1]
theorem total_false_0 : Safe (@F.false_0) := by
  apply safe
  apply calcOp (k:="false") (xs:=[]) r286 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_true_0 : Safe (@F.true_0) := by
  apply safe
  apply calcOp (k:="true") (xs:=[]) r996 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_strictness_false_0 : Safe (@F.strictness_false_0) := by
  apply safe
  apply calcOp (k:="strictness_false") (xs:=[]) r985 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_strictness_true_0 : Safe (@F.strictness_true_0) := by
  apply safe
  apply calcOp (k:="strictness_true") (xs:=[]) r986 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_throw_true_0 : Safe (@F.throw_true_0) := by
  apply safe
  apply calcOp (k:="throw_true") (xs:=[]) r995 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_throw_false_0 : Safe (@F.throw_false_0) := by
  apply safe
  apply calcOp (k:="throw_false") (xs:=[]) r993 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_throw_irrelevant_0 : Safe (@F.throw_irrelevant_0) := by
  apply safe
  apply calcOp (k:="throw_irrelevant") (xs:=[]) r994 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_provide_this_true_0 : Safe (@F.provide_this_true_0) := by
  apply safe
  apply calcOp (k:="provide_this_true") (xs:=[]) r451 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_implementation_prealloc_1 (x0 : E .t_prealloc) (h0 : x0.val.ok = true) : Safe (@F.implementation_prealloc_1 x0) := by
  apply safe
  apply calcOp (k:="implementation_prealloc") (xs:=[x0.val]) r296 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_inequality_op_3 (x0 : E .t_binary_op) (x1 : E .t_bool) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.inequality_op_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="inequality_op") (xs:=[x0.val, x1.val, x2.val]) r297 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_lazy_op_2 (x0 : E .t_binary_op) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.lazy_op_2 x0 x1) := by
  apply safe
  apply calcOp (k:="lazy_op") (xs:=[x0.val, x1.val]) r304 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_length_1 {a : Ty} (x0 : E (.seq a)) (h0 : x0.val.ok = true) : Safe (@F.length_1 a x0) := by
  apply safe
  apply calcOp (k:="length") (xs:=[x0.val]) r305 (by simp [h0])
  change (T.z _).ok = true
  simp [T.ok]
theorem total_method_of_preftype_1 (x0 : E .t_preftype) (h0 : x0.val.ok = true) : Safe (@F.method_of_preftype_1 x0) := by
  apply safe
  apply calcOp (k:="method_of_preftype") (xs:=[x0.val]) r309 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_neg_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.neg_1 x0) := by
  apply safe
  apply calcOp (k:="neg") (xs:=[x0.val]) r319 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_negb_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.negb_1 x0) := by
  apply safe
  apply calcOp (k:="negb") (xs:=[x0.val]) r320 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_nil_0 {a : Ty} : Safe (@F.nil_0 a) := by
  apply safe
  apply calcOp (k:="nil") (xs:=[]) r321 (rfl)
  exact goodAtom _
theorem total_null_0 : Safe (@F.null_0) := by
  apply safe
  apply calcOp (k:="null") (xs:=[]) r322 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_undef_0 : Safe (@F.undef_0) := by
  apply safe
  apply calcOp (k:="undef") (xs:=[]) r1012 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_other_preftypes_1 (x0 : E .t_preftype) (h0 : x0.val.ok = true) : Safe (@F.other_preftypes_1 x0) := by
  apply safe
  apply calcOp (k:="other_preftypes") (xs:=[x0.val]) r374 (by simp [h0])
  exact goodAtom _
theorem total_out_void_1 (x0 : E .t_state) (h0 : x0.val.ok = true) : Safe (@F.out_void_1 x0) := by
  apply safe
  apply calcOp (k:="out_void") (xs:=[x0.val]) r380 (by simp [h0])
  change (T.node "out_ter" [x0.val,result "normal"]).ok = true
  simp [T.ok,h0,goodResult "normal" (x:=emptyRV) (l:=emptyLab) (goodAtom _) (goodAtom _)]
theorem total_prepost_op_3 (x0 : E .t_unary_op) (x1 : E .t_unary) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.prepost_op_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="prepost_op") (xs:=[x0.val, x1.val, x2.val]) r435 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_prepost_unary_op_1 (x0 : E .t_unary_op) (h0 : x0.val.ok = true) : Safe (@F.prepost_unary_op_1 x0) := by
  apply safe
  apply calcOp (k:="prepost_unary_op") (xs:=[x0.val]) r436 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_regular_unary_op_1 (x0 : E .t_unary_op) (h0 : x0.val.ok = true) : Safe (@F.regular_unary_op_1 x0) := by
  apply safe
  apply calcOp (k:="regular_unary_op") (xs:=[x0.val]) r466 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_puremath_op_2 (x0 : E .t_binary_op) (x1 : E .t_math) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.puremath_op_2 x0 x1) := by
  apply safe
  apply calcOp (k:="puremath_op") (xs:=[x0.val, x1.val]) r452 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_regular_binary_op_1 (x0 : E .t_binary_op) (h0 : x0.val.ok = true) : Safe (@F.regular_binary_op_1 x0) := by
  apply safe
  apply calcOp (k:="regular_binary_op") (xs:=[x0.val]) r465 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_res_break_1 (x0 : E .t_label) (h0 : x0.val.ok = true) : Safe (@F.res_break_1 x0) := by
  apply safe
  apply calcOp (k:="res_break") (xs:=[x0.val]) r467 (by simp [h0])
  exact goodResult _ (goodAtom _) h0
theorem total_res_continue_1 (x0 : E .t_label) (h0 : x0.val.ok = true) : Safe (@F.res_continue_1 x0) := by
  apply safe
  apply calcOp (k:="res_continue") (xs:=[x0.val]) r468 (by simp [h0])
  exact goodResult _ (goodAtom _) h0
theorem total_res_empty_0 : Safe (@F.res_empty_0) := by
  apply safe
  apply calcOp (k:="res_empty") (xs:=[]) r469 (rfl)
  exact goodResult _ (goodAtom _) (goodAtom _)
theorem total_res_intro_3 (x0 : E .t_restype) (x1 : E .t_resvalue) (x2 : E .t_label) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.res_intro_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="res_intro") (xs:=[x0.val, x1.val, x2.val]) r470 (by simp [h0, h1, h2])
  change (T.node "res" [x0.val,asVal x1.val,x2.val]).ok = true
  simp [T.ok,h0,goodAs h1,h2]
theorem total_res_label_in_2 (x0 : E .t_res) (x1 : E (.seq .t_label)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.res_label_in_2 x0 x1) := by
  apply safe
  apply calcOp (k:="res_label_in") (xs:=[x0.val, x1.val]) r471 (by simp [h0, h1])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_res_normal_1 (x0 : E .t_resvalue) (h0 : x0.val.ok = true) : Safe (@F.res_normal_1 x0) := by
  apply safe
  apply calcOp (k:="res_normal") (xs:=[x0.val]) r472 (by simp [h0])
  exact goodResult _ h0 (goodAtom _)
theorem total_res_overwrite_value_if_empty_2 (x0 : E .t_resvalue) (x1 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.res_overwrite_value_if_empty_2 x0 x1) := by
  apply safe
  apply calcOp (k:="res_overwrite_value_if_empty") (xs:=[x0.val, x1.val]) r473 (by simp [h0, h1])
  change (if x1.val.atN 1 == emptyRV then x1.val.replaceAt 1 x0.val else x1.val).ok = true
  split
  · exact setOK 1 h1 h0
  · exact h1
theorem total_res_return_1 (x0 : E .t_resvalue) (h0 : x0.val.ok = true) : Safe (@F.res_return_1 x0) := by
  apply safe
  apply calcOp (k:="res_return") (xs:=[x0.val]) r474 (by simp [h0])
  exact goodResult _ h0 (goodAtom _)
theorem total_res_throw_1 (x0 : E .t_resvalue) (h0 : x0.val.ok = true) : Safe (@F.res_throw_1 x0) := by
  apply safe
  apply calcOp (k:="res_throw") (xs:=[x0.val]) r475 (by simp [h0])
  exact goodResult _ h0 (goodAtom _)
theorem total_res_type_1 (x0 : E .t_res) (h0 : x0.val.ok = true) (len0 : 0 < x0.val.args.length) : Safe (@F.res_type_1 x0) := by
  apply safe
  apply calcOp (k:="res_type") (xs:=[x0.val]) r476 (by simp [h0])
  exact (okAt h0 len0)
theorem total_res_value_1 (x0 : E .t_res) (h0 : x0.val.ok = true) (len0 : 1 < x0.val.args.length) : Safe (@F.res_value_1 x0) := by
  apply safe
  apply calcOp (k:="res_value") (xs:=[x0.val]) r477 (by simp [h0])
  exact (okAt h0 len0)
theorem total_resvalue_is_ref_1 (x0 : E .t_resvalue) (h0 : x0.val.ok = true) : Safe (@F.resvalue_is_ref_1 x0) := by
  apply safe
  apply calcOp (k:="resvalue_is_ref") (xs:=[x0.val]) r483 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_ret_2 {a : Ty} (x0 : E .t_state) (x1 : E a) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.ret_2 a x0 x1) := by
  apply safe
  apply calcOp (k:="ret") (xs:=[x0.val, x1.val]) r486 (by simp [h0, h1])
  change (T.node "specret_val" [x0.val,x1.val]).ok = true
  simp [T.ok,h0,h1]
theorem total_specret_val_2 {a : Ty} (x0 : E .t_state) (x1 : E a) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.specret_val_2 a x0 x1) := by
  apply safe
  apply calcOp (k:="specret_val") (xs:=[x0.val, x1.val]) r903 (by simp [h0, h1])
  change (T.node "specret_val" [x0.val,x1.val]).ok = true
  simp [T.ok,h0,h1]
theorem total_shift_op_3 (x0 : E .t_binary_op) (x1 : E .t_bool) (x2 : E .t_bits) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.shift_op_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="shift_op") (xs:=[x0.val, x1.val, x2.val]) r487 (by simp [h0, h1, h2])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_spec_to_primitive_auto_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_primitive_auto_1 x0) := by
  apply safe
  apply calcOp (k:="spec_to_primitive_auto") (xs:=[x0.val]) r897 (by simp [h0])
  change (T.node "spec_to_primitive" [x0.val,absent]).ok = true
  simp [T.ok,h0,absent,goodAtom]
theorem total_unsome_default_2 {a : Ty} (x0 : E a) (x1 : E (.opt a)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (presentArg : ¬ (x1.val == absent) = true → 0 < x1.val.args.length) : Safe (@F.unsome_default_2 a x0 x1) := by
  apply safe
  apply calcOp (k:="unsome_default") (xs:=[x0.val, x1.val]) r1013 (by simp [h0, h1])
  change (x1.val.orElseV x0.val).ok = true
  unfold T.orElseV
  split
  · exact h0
  · rename_i h; exact okAt h1 (presentArg h)
theorem total_vret_2 (x0 : E .t_state) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.vret_2 x0 x1) := by
  apply safe
  apply calcOp (k:="vret") (xs:=[x0.val, x1.val]) r1018 (by simp [h0, h1])
  change (T.node "specret_val" [x0.val,asVal x1.val]).ok = true
  simp [T.ok,h0,goodAs h1]
theorem total_sym47 {a : Ty} (x0 : E a) (x1 : E (.seq a)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.sym47 a x0 x1) := by
  apply safe
  apply calcOp (k:="::") (xs:=[x0.val, x1.val]) r47 (by simp [h0, h1])
  change (ls (x0.val :: x1.val.args)).ok = true
  simp [ls,T.ok,goodArgs h1,h0]
theorem total_abort_intercepted_expr_1 (x0 : E .t_ext_expr) (h0 : x0.val.ok = true) : Safe (@F.abort_intercepted_expr_1 x0) := by
  apply safe
  apply calcOp (k:="abort_intercepted_expr") (xs:=[x0.val]) r75 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_out_of_ext_expr_1 (x0 : E .t_ext_expr) (h0 : x0.val.ok = true) (pos : Positions x0.val) : Safe (@F.out_of_ext_expr_1 x0) := by
  apply safe
  apply calcOp (k:="out_of_ext_expr") (xs:=[x0.val]) r375 (by simp [h0])
  exact outOk h0 pos
theorem total_abort_intercepted_stat_1 (x0 : E .t_ext_stat) (h0 : x0.val.ok = true) : Safe (@F.abort_intercepted_stat_1 x0) := by
  apply safe
  apply calcOp (k:="abort_intercepted_stat") (xs:=[x0.val]) r78 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_out_of_ext_stat_1 (x0 : E .t_ext_stat) (h0 : x0.val.ok = true) (pos : Positions x0.val) : Safe (@F.out_of_ext_stat_1 x0) := by
  apply safe
  apply calcOp (k:="out_of_ext_stat") (xs:=[x0.val]) r378 (by simp [h0])
  exact outOk h0 pos
theorem total_abort_intercepted_prog_1 (x0 : E .t_ext_prog) (h0 : x0.val.ok = true) : Safe (@F.abort_intercepted_prog_1 x0) := by
  apply safe
  apply calcOp (k:="abort_intercepted_prog") (xs:=[x0.val]) r76 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_out_of_ext_prog_1 (x0 : E .t_ext_prog) (h0 : x0.val.ok = true) (pos : Positions x0.val) : Safe (@F.out_of_ext_prog_1 x0) := by
  apply safe
  apply calcOp (k:="out_of_ext_prog") (xs:=[x0.val]) r376 (by simp [h0])
  exact outOk h0 pos
theorem total_abort_intercepted_spec_1 {a : Ty} (x0 : E (.request a)) (h0 : x0.val.ok = true) : Safe (@F.abort_intercepted_spec_1 a x0) := by
  apply safe
  apply calcOp (k:="abort_intercepted_spec") (xs:=[x0.val]) r77 (by simp [h0])
  change (T.val _).ok = true
  simp [T.ok]
theorem total_out_of_ext_spec_1 {a : Ty} (x0 : E (.request a)) (h0 : x0.val.ok = true) (pos : Positions x0.val) : Safe (@F.out_of_ext_spec_1 a x0) := by
  apply safe
  apply calcOp (k:="out_of_ext_spec") (xs:=[x0.val]) r377 (by simp [h0])
  exact outOk h0 pos
theorem total_out_ter_2 (x0 : E .t_state) (x1 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.out_ter_2 x0 x1) := by
  apply safe
  apply calcOp (k:="out_ter") (xs:=[x0.val, x1.val]) r379 (by simp [h0, h1])
  change (T.node "out_ter" [x0.val,normal x1.val]).ok = true
  simp [T.ok,h0,okNormal h1]
theorem total_prim_bool_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.prim_bool_1 x0) := by
  apply safe
  apply calcOp (k:="prim_bool") (xs:=[x0.val]) r437 (by simp [h0])
  exact goodAs h0
theorem total_prim_null_0 : Safe (@F.prim_null_0) := by
  apply safe
  apply calcOp (k:="prim_null") (xs:=[]) r438 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_prim_number_1 (x0 : E .t_number) (h0 : x0.val.ok = true) : Safe (@F.prim_number_1 x0) := by
  apply safe
  apply calcOp (k:="prim_number") (xs:=[x0.val]) r439 (by simp [h0])
  exact goodAs h0
theorem total_prim_string_1 (x0 : E .t_string) (h0 : x0.val.ok = true) : Safe (@F.prim_string_1 x0) := by
  apply safe
  apply calcOp (k:="prim_string") (xs:=[x0.val]) r440 (by simp [h0])
  exact goodAs h0
theorem total_prim_undef_0 : Safe (@F.prim_undef_0) := by
  apply safe
  apply calcOp (k:="prim_undef") (xs:=[]) r441 (rfl)
  change (T.val _).ok = true
  simp [T.ok]
theorem total_resvalue_ref_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) : Safe (@F.resvalue_ref_1 x0) := by
  apply safe
  apply calcOp (k:="resvalue_ref") (xs:=[x0.val]) r484 (by simp [h0])
  exact goodAs h0
theorem total_resvalue_value_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.resvalue_value_1 x0) := by
  apply safe
  apply calcOp (k:="resvalue_value") (xs:=[x0.val]) r485 (by simp [h0])
  exact goodAs h0
theorem total_value_object_1 (x0 : E .t_object_loc) (h0 : x0.val.ok = true) : Safe (@F.value_object_1 x0) := by
  apply safe
  apply calcOp (k:="value_object") (xs:=[x0.val]) r1015 (by simp [h0])
  exact goodAs h0
theorem total_value_prim_1 (x0 : E .t_prim) (h0 : x0.val.ok = true) : Safe (@F.value_prim_1 x0) := by
  apply safe
  apply calcOp (k:="value_prim") (xs:=[x0.val]) r1016 (by simp [h0])
  exact goodAs h0
theorem total_apply_2 (x0 : E .t_unary) (x1 : E .t_number) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u1 : Number) (e1 : x1.val = num u1) (key : String) (e0 : x0.val = atom key) (hk : key ∈ ["add_one","sub_one"]) : Safe (@F.apply_2 x0 x1) := by
  apply safe
  apply calcOp (k:="apply") (xs:=[x0.val, x1.val]) r82 (by simp [h0, h1])
  rw [e1, e0]
  exact unaryOK hk u1
theorem total_apply_3 (x0 : E .t_math) (x1 : E .t_number) (x2 : E .t_number) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (u1 : Number) (e1 : x1.val = num u1) (u2 : Number) (e2 : x2.val = num u2) (hk : x0.val.tag ∈ "JsNumber.add" :: maths) : Safe (@F.apply_3 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="apply") (xs:=[x0.val, x1.val, x2.val]) r83 (by simp [h0, h1, h2])
  rw [e1, e2]
  exact mathOK hk _ _
theorem total_alt0 (x0 : E .t_conv) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u1 : Objects.Value) (e1 : x1.val = .val u1) (key : String) (e0 : x0.val = atom key) (hk : key ∈ unaryFns) : Safe (@F.alt0 x0 x1) := by
  apply safe
  apply calcOp (k:="apply") (xs:=[x0.val, x1.val]) r82 (by simp [h0, h1])
  rw [e1, e0]
  exact convOK hk u1
theorem total_alt1 (x0 : E .t_specfn) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (u1 : Objects.Value) (e1 : x1.val = .val u1) (key : String) (e0 : x0.val = atom key) (hk : key ∈ unaryFns) : Safe (@F.alt1 x0 x1) := by
  apply safe
  apply calcOp (k:="apply") (xs:=[x0.val, x1.val]) r82 (by simp [h0, h1])
  rw [e1, e0]
  exact convOK hk u1
theorem total_alt2 (x0 : E .t_bits) (x1 : E .t_int) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (u1 : Int) (e1 : x1.val = .z u1) (u2 : Int) (e2 : x2.val = .z u2) (hk : x0.val.tag ∈ bitFns ++ shifts) : Safe (@F.alt2 x0 x1 x2) := by
  apply safe
  apply calcOp (k:="apply") (xs:=[x0.val, x1.val, x2.val]) r83 (by simp [h0, h1, h2])
  rw [e1, e2]
  exact bitsOK hk _ _
end JsProof.JSCert.Typed.Total
