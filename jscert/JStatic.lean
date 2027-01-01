import JRoute0
import JRoute1
import JRoute2
import JRoute3
import JRoute4
import JRoute5
import JValid
namespace JsProof.JSCert.Typed.Total
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
theorem total_sym42 {a b : Ty} (x0 : E a) (x1 : E b) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.sym42 a b x0 x1) := by
  apply safe
  exact node (k:=",") (xs:=[x0.val, x1.val]) r42 (by simp [h0, h1])
theorem total_JsNumber_add_0 : Safe (@F.JsNumber_add_0) := by
  apply safe
  exact node (k:="JsNumber.add") (xs:=[]) r55 (rfl)
theorem total_None_0 {a : Ty} : Safe (@F.None_0 a) := by
  apply safe
  exact node (k:="None") (xs:=[]) r69 (rfl)
theorem total_Some_1 {a : Ty} (x0 : E a) (h0 : x0.val.ok = true) : Safe (@F.Some_1 a x0) := by
  apply safe
  exact node (k:="Some") (xs:=[x0.val]) r70 (by simp [h0])
theorem total_eqSection_1 {a : Ty} (x0 : E a) (h0 : x0.val.ok = true) : Safe (@F.eqSection_1 a x0) := by
  apply safe
  exact node (k:="eqSection") (xs:=[x0.val]) r184 (by simp [h0])
theorem total_object_class__0 : Safe (@F.object_class__0) := by
  apply safe
  exact node (k:="object_class_") (xs:=[]) r330 (rfl)
theorem total_object_get__0 : Safe (@F.object_get__0) := by
  apply safe
  exact node (k:="object_get_") (xs:=[]) r342 (rfl)
theorem total_object_get_own_prop__0 : Safe (@F.object_get_own_prop__0) := by
  apply safe
  exact node (k:="object_get_own_prop_") (xs:=[]) r343 (rfl)
theorem total_object_get_prop__0 : Safe (@F.object_get_prop__0) := by
  apply safe
  exact node (k:="object_get_prop_") (xs:=[]) r345 (rfl)
theorem total_object_put__0 : Safe (@F.object_put__0) := by
  apply safe
  exact node (k:="object_put_") (xs:=[]) r359 (rfl)
theorem total_object_can_put__0 : Safe (@F.object_can_put__0) := by
  apply safe
  exact node (k:="object_can_put_") (xs:=[]) r328 (rfl)
theorem total_object_has_prop__0 : Safe (@F.object_has_prop__0) := by
  apply safe
  exact node (k:="object_has_prop_") (xs:=[]) r347 (rfl)
theorem total_object_delete__0 : Safe (@F.object_delete__0) := by
  apply safe
  exact node (k:="object_delete_") (xs:=[]) r336 (rfl)
theorem total_object_default_value__0 : Safe (@F.object_default_value__0) := by
  apply safe
  exact node (k:="object_default_value_") (xs:=[]) r334 (rfl)
theorem total_object_define_own_prop__0 : Safe (@F.object_define_own_prop__0) := by
  apply safe
  exact node (k:="object_define_own_prop_") (xs:=[]) r335 (rfl)
theorem total_object_construct__0 : Safe (@F.object_construct__0) := by
  apply safe
  exact node (k:="object_construct_") (xs:=[]) r333 (rfl)
theorem total_object_call__0 : Safe (@F.object_call__0) := by
  apply safe
  exact node (k:="object_call_") (xs:=[]) r327 (rfl)
theorem total_object_has_instance__0 : Safe (@F.object_has_instance__0) := by
  apply safe
  exact node (k:="object_has_instance_") (xs:=[]) r346 (rfl)
theorem total_object_scope__0 : Safe (@F.object_scope__0) := by
  apply safe
  exact node (k:="object_scope_") (xs:=[]) r361 (rfl)
theorem total_object_formal_parameters__0 : Safe (@F.object_formal_parameters__0) := by
  apply safe
  exact node (k:="object_formal_parameters_") (xs:=[]) r341 (rfl)
theorem total_object_code__0 : Safe (@F.object_code__0) := by
  apply safe
  exact node (k:="object_code_") (xs:=[]) r332 (rfl)
theorem total_object_target_function__0 : Safe (@F.object_target_function__0) := by
  apply safe
  exact node (k:="object_target_function_") (xs:=[]) r366 (rfl)
theorem total_object_bound_this__0 : Safe (@F.object_bound_this__0) := by
  apply safe
  exact node (k:="object_bound_this_") (xs:=[]) r326 (rfl)
theorem total_object_bound_args__0 : Safe (@F.object_bound_args__0) := by
  apply safe
  exact node (k:="object_bound_args_") (xs:=[]) r325 (rfl)
theorem total_object_parameter_map__0 : Safe (@F.object_parameter_map__0) := by
  apply safe
  exact node (k:="object_parameter_map_") (xs:=[]) r351 (rfl)
theorem total_lit0 : Safe (@F.lit0) := by
  apply safe
  exact textRoute (s:=" = ") r0 (by decide +kernel)
theorem total_lit1 : Safe (@F.lit1) := by
  apply safe
  exact textRoute (s:="") r1 (by decide +kernel)
theorem total_lit2 : Safe (@F.lit2) := by
  apply safe
  exact textRoute (s:=",") r2 (by decide +kernel)
theorem total_lit3 : Safe (@F.lit3) := by
  apply safe
  exact textRoute (s:="0") r3 (by decide +kernel)
theorem total_lit4 : Safe (@F.lit4) := by
  apply safe
  exact textRoute (s:=": ") r4 (by decide +kernel)
theorem total_lit5 : Safe (@F.lit5) := by
  apply safe
  exact textRoute (s:=";") r5 (by decide +kernel)
theorem total_lit6 : Safe (@F.lit6) := by
  apply safe
  exact textRoute (s:="Arguments") r6 (by decide +kernel)
theorem total_lit7 : Safe (@F.lit7) := by
  apply safe
  exact textRoute (s:="Array") r7 (by decide +kernel)
theorem total_lit8 : Safe (@F.lit8) := by
  apply safe
  exact textRoute (s:="Boolean") r8 (by decide +kernel)
theorem total_lit9 : Safe (@F.lit9) := by
  apply safe
  exact textRoute (s:="Error") r9 (by decide +kernel)
theorem total_lit10 : Safe (@F.lit10) := by
  apply safe
  exact textRoute (s:="Function") r10 (by decide +kernel)
theorem total_lit11 : Safe (@F.lit11) := by
  apply safe
  exact textRoute (s:="Number") r11 (by decide +kernel)
theorem total_lit12 : Safe (@F.lit12) := by
  apply safe
  exact textRoute (s:="Object") r12 (by decide +kernel)
theorem total_lit13 : Safe (@F.lit13) := by
  apply safe
  exact textRoute (s:="String") r13 (by decide +kernel)
theorem total_lit14 : Safe (@F.lit14) := by
  apply safe
  exact textRoute (s:="[object ") r14 (by decide +kernel)
theorem total_lit15 : Safe (@F.lit15) := by
  apply safe
  exact textRoute (s:="[object Null]") r15 (by decide +kernel)
theorem total_lit16 : Safe (@F.lit16) := by
  apply safe
  exact textRoute (s:="[object Undefined]") r16 (by decide +kernel)
theorem total_lit17 : Safe (@F.lit17) := by
  apply safe
  exact textRoute (s:="]") r17 (by decide +kernel)
theorem total_lit18 : Safe (@F.lit18) := by
  apply safe
  exact textRoute (s:="_arg") r18 (by decide +kernel)
theorem total_lit19 : Safe (@F.lit19) := by
  apply safe
  exact textRoute (s:="arguments") r19 (by decide +kernel)
theorem total_lit20 : Safe (@F.lit20) := by
  apply safe
  exact textRoute (s:="callee") r20 (by decide +kernel)
theorem total_lit21 : Safe (@F.lit21) := by
  apply safe
  exact textRoute (s:="caller") r21 (by decide +kernel)
theorem total_lit22 : Safe (@F.lit22) := by
  apply safe
  exact textRoute (s:="configurable") r22 (by decide +kernel)
theorem total_lit23 : Safe (@F.lit23) := by
  apply safe
  exact textRoute (s:="constructor") r23 (by decide +kernel)
theorem total_lit24 : Safe (@F.lit24) := by
  apply safe
  exact textRoute (s:="enumerable") r24 (by decide +kernel)
theorem total_lit25 : Safe (@F.lit25) := by
  apply safe
  exact textRoute (s:="get") r25 (by decide +kernel)
theorem total_lit26 : Safe (@F.lit26) := by
  apply safe
  exact textRoute (s:="join") r26 (by decide +kernel)
theorem total_lit27 : Safe (@F.lit27) := by
  apply safe
  exact textRoute (s:="length") r27 (by decide +kernel)
theorem total_lit28 : Safe (@F.lit28) := by
  apply safe
  exact textRoute (s:="message") r28 (by decide +kernel)
theorem total_lit29 : Safe (@F.lit29) := by
  apply safe
  exact textRoute (s:="name") r29 (by decide +kernel)
theorem total_lit30 : Safe (@F.lit30) := by
  apply safe
  exact textRoute (s:="prototype") r30 (by decide +kernel)
theorem total_lit31 : Safe (@F.lit31) := by
  apply safe
  exact textRoute (s:="return ") r31 (by decide +kernel)
theorem total_lit32 : Safe (@F.lit32) := by
  apply safe
  exact textRoute (s:="set") r32 (by decide +kernel)
theorem total_lit33 : Safe (@F.lit33) := by
  apply safe
  exact textRoute (s:="undefined") r33 (by decide +kernel)
theorem total_lit34 : Safe (@F.lit34) := by
  apply safe
  exact textRoute (s:="value") r34 (by decide +kernel)
theorem total_lit35 : Safe (@F.lit35) := by
  apply safe
  exact textRoute (s:="writable") r35 (by decide +kernel)
theorem total_binary_op_add_0 : Safe (@F.binary_op_add_0) := by
  apply safe
  exact node (k:="binary_op_add") (xs:=[]) r112 (rfl)
theorem total_binary_op_coma_0 : Safe (@F.binary_op_coma_0) := by
  apply safe
  exact node (k:="binary_op_coma") (xs:=[]) r113 (rfl)
theorem total_binary_op_disequal_0 : Safe (@F.binary_op_disequal_0) := by
  apply safe
  exact node (k:="binary_op_disequal") (xs:=[]) r114 (rfl)
theorem total_binary_op_equal_0 : Safe (@F.binary_op_equal_0) := by
  apply safe
  exact node (k:="binary_op_equal") (xs:=[]) r115 (rfl)
theorem total_binary_op_in_0 : Safe (@F.binary_op_in_0) := by
  apply safe
  exact node (k:="binary_op_in") (xs:=[]) r116 (rfl)
theorem total_binary_op_instanceof_0 : Safe (@F.binary_op_instanceof_0) := by
  apply safe
  exact node (k:="binary_op_instanceof") (xs:=[]) r117 (rfl)
theorem total_binary_op_strict_disequal_0 : Safe (@F.binary_op_strict_disequal_0) := by
  apply safe
  exact node (k:="binary_op_strict_disequal") (xs:=[]) r118 (rfl)
theorem total_binary_op_strict_equal_0 : Safe (@F.binary_op_strict_equal_0) := by
  apply safe
  exact node (k:="binary_op_strict_equal") (xs:=[]) r119 (rfl)
theorem total_builtin_can_put_default_0 : Safe (@F.builtin_can_put_default_0) := by
  apply safe
  exact node (k:="builtin_can_put_default") (xs:=[]) r121 (rfl)
theorem total_builtin_default_value_default_0 : Safe (@F.builtin_default_value_default_0) := by
  apply safe
  exact node (k:="builtin_default_value_default") (xs:=[]) r122 (rfl)
theorem total_builtin_define_own_prop_args_obj_0 : Safe (@F.builtin_define_own_prop_args_obj_0) := by
  apply safe
  exact node (k:="builtin_define_own_prop_args_obj") (xs:=[]) r123 (rfl)
theorem total_builtin_define_own_prop_array_0 : Safe (@F.builtin_define_own_prop_array_0) := by
  apply safe
  exact node (k:="builtin_define_own_prop_array") (xs:=[]) r124 (rfl)
theorem total_builtin_define_own_prop_default_0 : Safe (@F.builtin_define_own_prop_default_0) := by
  apply safe
  exact node (k:="builtin_define_own_prop_default") (xs:=[]) r125 (rfl)
theorem total_builtin_delete_args_obj_0 : Safe (@F.builtin_delete_args_obj_0) := by
  apply safe
  exact node (k:="builtin_delete_args_obj") (xs:=[]) r126 (rfl)
theorem total_builtin_delete_default_0 : Safe (@F.builtin_delete_default_0) := by
  apply safe
  exact node (k:="builtin_delete_default") (xs:=[]) r127 (rfl)
theorem total_builtin_get_args_obj_0 : Safe (@F.builtin_get_args_obj_0) := by
  apply safe
  exact node (k:="builtin_get_args_obj") (xs:=[]) r128 (rfl)
theorem total_builtin_get_default_0 : Safe (@F.builtin_get_default_0) := by
  apply safe
  exact node (k:="builtin_get_default") (xs:=[]) r129 (rfl)
theorem total_builtin_get_function_0 : Safe (@F.builtin_get_function_0) := by
  apply safe
  exact node (k:="builtin_get_function") (xs:=[]) r130 (rfl)
theorem total_builtin_get_own_prop_args_obj_0 : Safe (@F.builtin_get_own_prop_args_obj_0) := by
  apply safe
  exact node (k:="builtin_get_own_prop_args_obj") (xs:=[]) r131 (rfl)
theorem total_builtin_get_own_prop_default_0 : Safe (@F.builtin_get_own_prop_default_0) := by
  apply safe
  exact node (k:="builtin_get_own_prop_default") (xs:=[]) r132 (rfl)
theorem total_builtin_get_own_prop_string_0 : Safe (@F.builtin_get_own_prop_string_0) := by
  apply safe
  exact node (k:="builtin_get_own_prop_string") (xs:=[]) r133 (rfl)
theorem total_builtin_get_prop_default_0 : Safe (@F.builtin_get_prop_default_0) := by
  apply safe
  exact node (k:="builtin_get_prop_default") (xs:=[]) r134 (rfl)
theorem total_builtin_has_instance_after_bind_0 : Safe (@F.builtin_has_instance_after_bind_0) := by
  apply safe
  exact node (k:="builtin_has_instance_after_bind") (xs:=[]) r135 (rfl)
theorem total_builtin_has_instance_function_0 : Safe (@F.builtin_has_instance_function_0) := by
  apply safe
  exact node (k:="builtin_has_instance_function") (xs:=[]) r136 (rfl)
theorem total_builtin_has_prop_default_0 : Safe (@F.builtin_has_prop_default_0) := by
  apply safe
  exact node (k:="builtin_has_prop_default") (xs:=[]) r137 (rfl)
theorem total_builtin_put_default_0 : Safe (@F.builtin_put_default_0) := by
  apply safe
  exact node (k:="builtin_put_default") (xs:=[]) r138 (rfl)
theorem total_call_after_bind_0 : Safe (@F.call_after_bind_0) := by
  apply safe
  exact node (k:="call_after_bind") (xs:=[]) r139 (rfl)
theorem total_call_default_0 : Safe (@F.call_default_0) := by
  apply safe
  exact node (k:="call_default") (xs:=[]) r140 (rfl)
theorem total_call_prealloc_1 (x0 : E .t_prealloc) (h0 : x0.val.ok = true) : Safe (@F.call_prealloc_1 x0) := by
  apply safe
  exact node (k:="call_prealloc") (xs:=[x0.val]) r141 (by simp [h0])
theorem total_codetype_eval_0 : Safe (@F.codetype_eval_0) := by
  apply safe
  exact node (k:="codetype_eval") (xs:=[]) r143 (rfl)
theorem total_codetype_func_0 : Safe (@F.codetype_func_0) := by
  apply safe
  exact node (k:="codetype_func") (xs:=[]) r144 (rfl)
theorem total_codetype_global_0 : Safe (@F.codetype_global_0) := by
  apply safe
  exact node (k:="codetype_global") (xs:=[]) r145 (rfl)
theorem total_construct_after_bind_0 : Safe (@F.construct_after_bind_0) := by
  apply safe
  exact node (k:="construct_after_bind") (xs:=[]) r146 (rfl)
theorem total_construct_default_0 : Safe (@F.construct_default_0) := by
  apply safe
  exact node (k:="construct_default") (xs:=[]) r147 (rfl)
theorem total_construct_prealloc_1 (x0 : E .t_prealloc) (h0 : x0.val.ok = true) : Safe (@F.construct_prealloc_1 x0) := by
  apply safe
  exact node (k:="construct_prealloc") (xs:=[x0.val]) r148 (by simp [h0])
theorem total_element_func_decl_3 (x0 : E .t_string) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.element_func_decl_3 x0 x1 x2) := by
  apply safe
  exact node (k:="element_func_decl") (xs:=[x0.val, x1.val, x2.val]) r176 (by simp [h0, h1, h2])
theorem total_element_stat_1 (x0 : E .t_stat) (h0 : x0.val.ok = true) : Safe (@F.element_stat_1 x0) := by
  apply safe
  exact node (k:="element_stat") (xs:=[x0.val]) r177 (by simp [h0])
theorem total_env_record_decl_1 (x0 : E .t_decl_env_record) (h0 : x0.val.ok = true) : Safe (@F.env_record_decl_1 x0) := by
  apply safe
  exact node (k:="env_record_decl") (xs:=[x0.val]) r180 (by simp [h0])
theorem total_env_record_object_2 (x0 : E .t_object_loc) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.env_record_object_2 x0 x1) := by
  apply safe
  exact node (k:="env_record_object") (xs:=[x0.val, x1.val]) r181 (by simp [h0, h1])
theorem total_expr_access_2 (x0 : E .t_expr) (x1 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_access_2 x0 x1) := by
  apply safe
  exact node (k:="expr_access") (xs:=[x0.val, x1.val]) r194 (by simp [h0, h1])
theorem total_expr_access_1_2 (x0 : E (.reply .t_value)) (x1 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_access_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_access_1") (xs:=[x0.val, x1.val]) r195 (by simp [h0, h1])
theorem total_expr_access_2_2 (x0 : E .t_value) (x1 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_access_2_2 x0 x1) := by
  apply safe
  exact node (k:="expr_access_2") (xs:=[x0.val, x1.val]) r196 (by simp [h0, h1])
theorem total_expr_access_3_3 (x0 : E .t_value) (x1 : E .t_out) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_access_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_access_3") (xs:=[x0.val, x1.val, x2.val]) r197 (by simp [h0, h1, h2])
theorem total_expr_access_4_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_access_4_2 x0 x1) := by
  apply safe
  exact node (k:="expr_access_4") (xs:=[x0.val, x1.val]) r198 (by simp [h0, h1])
theorem total_expr_array_1 (x0 : E (.seq (.opt .t_expr))) (h0 : x0.val.ok = true) : Safe (@F.expr_array_1 x0) := by
  apply safe
  exact node (k:="expr_array") (xs:=[x0.val]) r199 (by simp [h0])
theorem total_expr_array_0_2 (x0 : E .t_out) (x1 : E (.seq (.opt .t_expr))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_array_0_2 x0 x1) := by
  apply safe
  exact node (k:="expr_array_0") (xs:=[x0.val, x1.val]) r200 (by simp [h0, h1])
theorem total_expr_array_1_2 (x0 : E .t_object_loc) (x1 : E (.seq (.opt .t_expr))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_array_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_array_1") (xs:=[x0.val, x1.val]) r201 (by simp [h0, h1])
theorem total_expr_array_2_3 (x0 : E .t_object_loc) (x1 : E (.seq (.opt .t_expr))) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_array_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_array_2") (xs:=[x0.val, x1.val, x2.val]) r202 (by simp [h0, h1, h2])
theorem total_expr_array_3_3 (x0 : E .t_object_loc) (x1 : E (.seq (.opt .t_expr))) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_array_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_array_3") (xs:=[x0.val, x1.val, x2.val]) r203 (by simp [h0, h1, h2])
theorem total_expr_array_3_1_4 (x0 : E .t_object_loc) (x1 : E (.reply .t_value)) (x2 : E (.seq (.opt .t_expr))) (x3 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_array_3_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_array_3_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r204 (by simp [h0, h1, h2, h3])
theorem total_expr_array_3_2_5 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_out) (x3 : E (.seq (.opt .t_expr))) (x4 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.expr_array_3_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="expr_array_3_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r205 (by simp [h0, h1, h2, h3, h4])
theorem total_expr_array_3_3_5 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.reply .t_int)) (x3 : E (.seq (.opt .t_expr))) (x4 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.expr_array_3_3_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="expr_array_3_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r206 (by simp [h0, h1, h2, h3, h4])
theorem total_expr_array_3_4_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_out) (x3 : E (.seq (.opt .t_expr))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_array_3_4_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_array_3_4") (xs:=[x0.val, x1.val, x2.val, x3.val]) r207 (by simp [h0, h1, h2, h3])
theorem total_expr_array_3_5_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E (.seq (.opt .t_expr))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_array_3_5_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_array_3_5") (xs:=[x0.val, x1.val, x2.val]) r208 (by simp [h0, h1, h2])
theorem total_expr_array_add_length_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_array_add_length_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_array_add_length") (xs:=[x0.val, x1.val, x2.val]) r209 (by simp [h0, h1, h2])
theorem total_expr_array_add_length_0_2 (x0 : E .t_object_loc) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_array_add_length_0_2 x0 x1) := by
  apply safe
  exact node (k:="expr_array_add_length_0") (xs:=[x0.val, x1.val]) r210 (by simp [h0, h1])
theorem total_expr_array_add_length_1_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_array_add_length_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_array_add_length_1") (xs:=[x0.val, x1.val, x2.val]) r211 (by simp [h0, h1, h2])
theorem total_expr_array_add_length_2_3 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_array_add_length_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_array_add_length_2") (xs:=[x0.val, x1.val, x2.val]) r212 (by simp [h0, h1, h2])
theorem total_expr_array_add_length_3_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_array_add_length_3_2 x0 x1) := by
  apply safe
  exact node (k:="expr_array_add_length_3") (xs:=[x0.val, x1.val]) r213 (by simp [h0, h1])
theorem total_expr_array_add_length_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_array_add_length_4_2 x0 x1) := by
  apply safe
  exact node (k:="expr_array_add_length_4") (xs:=[x0.val, x1.val]) r214 (by simp [h0, h1])
theorem total_expr_assign_3 (x0 : E .t_expr) (x1 : E (.opt .t_binary_op)) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_assign_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_assign") (xs:=[x0.val, x1.val, x2.val]) r215 (by simp [h0, h1, h2])
theorem total_expr_assign_1_3 (x0 : E .t_out) (x1 : E (.opt .t_binary_op)) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_assign_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_assign_1") (xs:=[x0.val, x1.val, x2.val]) r216 (by simp [h0, h1, h2])
theorem total_expr_assign_2_4 (x0 : E .t_res) (x1 : E (.reply .t_value)) (x2 : E .t_binary_op) (x3 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_assign_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_assign_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r217 (by simp [h0, h1, h2, h3])
theorem total_expr_assign_3_4 (x0 : E .t_res) (x1 : E .t_value) (x2 : E .t_binary_op) (x3 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_assign_3_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_assign_3") (xs:=[x0.val, x1.val, x2.val, x3.val]) r218 (by simp [h0, h1, h2, h3])
theorem total_expr_assign_3'_2 (x0 : E .t_res) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_assign_3'_2 x0 x1) := by
  apply safe
  exact node (k:="expr_assign_3'") (xs:=[x0.val, x1.val]) r219 (by simp [h0, h1])
theorem total_expr_assign_4_2 (x0 : E .t_res) (x1 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_assign_4_2 x0 x1) := by
  apply safe
  exact node (k:="expr_assign_4") (xs:=[x0.val, x1.val]) r220 (by simp [h0, h1])
theorem total_expr_assign_5_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_assign_5_2 x0 x1) := by
  apply safe
  exact node (k:="expr_assign_5") (xs:=[x0.val, x1.val]) r221 (by simp [h0, h1])
theorem total_expr_binary_op_3 (x0 : E .t_expr) (x1 : E .t_binary_op) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_binary_op_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_binary_op") (xs:=[x0.val, x1.val, x2.val]) r222 (by simp [h0, h1, h2])
theorem total_expr_binary_op_1_3 (x0 : E .t_binary_op) (x1 : E (.reply .t_value)) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_binary_op_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_binary_op_1") (xs:=[x0.val, x1.val, x2.val]) r223 (by simp [h0, h1, h2])
theorem total_expr_binary_op_2_3 (x0 : E .t_binary_op) (x1 : E .t_value) (x2 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_binary_op_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_binary_op_2") (xs:=[x0.val, x1.val, x2.val]) r224 (by simp [h0, h1, h2])
theorem total_expr_binary_op_3_3 (x0 : E .t_binary_op) (x1 : E .t_value) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_binary_op_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_binary_op_3") (xs:=[x0.val, x1.val, x2.val]) r225 (by simp [h0, h1, h2])
theorem total_expr_binary_op_add_1_1 (x0 : E (.reply (.pair .t_value .t_value))) (h0 : x0.val.ok = true) : Safe (@F.expr_binary_op_add_1_1 x0) := by
  apply safe
  exact node (k:="expr_binary_op_add_1") (xs:=[x0.val]) r226 (by simp [h0])
theorem total_expr_binary_op_add_string_1_1 (x0 : E (.reply (.pair .t_value .t_value))) (h0 : x0.val.ok = true) : Safe (@F.expr_binary_op_add_string_1_1 x0) := by
  apply safe
  exact node (k:="expr_binary_op_add_string_1") (xs:=[x0.val]) r227 (by simp [h0])
theorem total_expr_binary_op_disequal_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.expr_binary_op_disequal_1_1 x0) := by
  apply safe
  exact node (k:="expr_binary_op_disequal_1") (xs:=[x0.val]) r228 (by simp [h0])
theorem total_expr_binary_op_in_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_binary_op_in_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_binary_op_in_1") (xs:=[x0.val, x1.val]) r229 (by simp [h0, h1])
theorem total_expr_bitwise_op_1_3 (x0 : E .t_bits) (x1 : E (.reply .t_int)) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_bitwise_op_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_bitwise_op_1") (xs:=[x0.val, x1.val, x2.val]) r230 (by simp [h0, h1, h2])
theorem total_expr_bitwise_op_2_3 (x0 : E .t_bits) (x1 : E .t_int) (x2 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_bitwise_op_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_bitwise_op_2") (xs:=[x0.val, x1.val, x2.val]) r231 (by simp [h0, h1, h2])
theorem total_expr_call_2 (x0 : E .t_expr) (x1 : E (.seq .t_expr)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_call_2 x0 x1) := by
  apply safe
  exact node (k:="expr_call") (xs:=[x0.val, x1.val]) r232 (by simp [h0, h1])
theorem total_expr_call_1_3 (x0 : E .t_out) (x1 : E .t_bool) (x2 : E (.seq .t_expr)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_call_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_call_1") (xs:=[x0.val, x1.val, x2.val]) r233 (by simp [h0, h1, h2])
theorem total_expr_call_2_4 (x0 : E .t_res) (x1 : E .t_bool) (x2 : E (.seq .t_expr)) (x3 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_call_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_call_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r234 (by simp [h0, h1, h2, h3])
theorem total_expr_call_3_4 (x0 : E .t_res) (x1 : E .t_value) (x2 : E .t_bool) (x3 : E (.reply (.seq .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_call_3_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_call_3") (xs:=[x0.val, x1.val, x2.val, x3.val]) r235 (by simp [h0, h1, h2, h3])
theorem total_expr_call_4_4 (x0 : E .t_res) (x1 : E .t_object_loc) (x2 : E .t_bool) (x3 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_call_4_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_call_4") (xs:=[x0.val, x1.val, x2.val, x3.val]) r236 (by simp [h0, h1, h2, h3])
theorem total_expr_call_5_4 (x0 : E .t_object_loc) (x1 : E .t_bool) (x2 : E (.seq .t_value)) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_call_5_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_call_5") (xs:=[x0.val, x1.val, x2.val, x3.val]) r237 (by simp [h0, h1, h2, h3])
theorem total_expr_conditional_3 (x0 : E .t_expr) (x1 : E .t_expr) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_conditional_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_conditional") (xs:=[x0.val, x1.val, x2.val]) r238 (by simp [h0, h1, h2])
theorem total_expr_conditional_1_3 (x0 : E (.reply .t_value)) (x1 : E .t_expr) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_conditional_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_conditional_1") (xs:=[x0.val, x1.val, x2.val]) r239 (by simp [h0, h1, h2])
theorem total_expr_conditional_2_1 (x0 : E (.reply .t_value)) (h0 : x0.val.ok = true) : Safe (@F.expr_conditional_2_1 x0) := by
  apply safe
  exact node (k:="expr_conditional_2") (xs:=[x0.val]) r240 (by simp [h0])
theorem total_expr_delete_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.expr_delete_1_1 x0) := by
  apply safe
  exact node (k:="expr_delete_1") (xs:=[x0.val]) r241 (by simp [h0])
theorem total_expr_delete_2_1 (x0 : E .t_ref) (h0 : x0.val.ok = true) : Safe (@F.expr_delete_2_1 x0) := by
  apply safe
  exact node (k:="expr_delete_2") (xs:=[x0.val]) r242 (by simp [h0])
theorem total_expr_delete_3_2 (x0 : E .t_ref) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_delete_3_2 x0 x1) := by
  apply safe
  exact node (k:="expr_delete_3") (xs:=[x0.val, x1.val]) r243 (by simp [h0, h1])
theorem total_expr_delete_4_2 (x0 : E .t_ref) (x1 : E .t_env_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_delete_4_2 x0 x1) := by
  apply safe
  exact node (k:="expr_delete_4") (xs:=[x0.val, x1.val]) r244 (by simp [h0, h1])
theorem total_expr_function_3 (x0 : E (.opt .t_string)) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_function_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_function") (xs:=[x0.val, x1.val, x2.val]) r245 (by simp [h0, h1, h2])
theorem total_expr_function_1_6 (x0 : E .t_string) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) (x3 : E .t_env_loc) (x4 : E (.seq .t_env_loc)) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.expr_function_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="expr_function_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r246 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_expr_function_2_3 (x0 : E .t_string) (x1 : E .t_env_loc) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_function_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_function_2") (xs:=[x0.val, x1.val, x2.val]) r247 (by simp [h0, h1, h2])
theorem total_expr_function_3_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_function_3_2 x0 x1) := by
  apply safe
  exact node (k:="expr_function_3") (xs:=[x0.val, x1.val]) r248 (by simp [h0, h1])
theorem total_expr_identifier_1 (x0 : E .t_string) (h0 : x0.val.ok = true) : Safe (@F.expr_identifier_1 x0) := by
  apply safe
  exact node (k:="expr_identifier") (xs:=[x0.val]) r249 (by simp [h0])
theorem total_expr_identifier_1_1 (x0 : E (.reply .t_ref)) (h0 : x0.val.ok = true) : Safe (@F.expr_identifier_1_1 x0) := by
  apply safe
  exact node (k:="expr_identifier_1") (xs:=[x0.val]) r250 (by simp [h0])
theorem total_expr_inequality_op_1_4 (x0 : E .t_bool) (x1 : E .t_bool) (x2 : E .t_value) (x3 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_inequality_op_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_inequality_op_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r251 (by simp [h0, h1, h2, h3])
theorem total_expr_inequality_op_2_3 (x0 : E .t_bool) (x1 : E .t_bool) (x2 : E (.reply (.pair .t_value .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_inequality_op_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_inequality_op_2") (xs:=[x0.val, x1.val, x2.val]) r252 (by simp [h0, h1, h2])
theorem total_expr_lazy_op_1_3 (x0 : E .t_bool) (x1 : E (.reply .t_value)) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_lazy_op_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_lazy_op_1") (xs:=[x0.val, x1.val, x2.val]) r253 (by simp [h0, h1, h2])
theorem total_expr_lazy_op_2_4 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_out) (x3 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_lazy_op_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_lazy_op_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r254 (by simp [h0, h1, h2, h3])
theorem total_expr_lazy_op_2_1_1 (x0 : E (.reply .t_value)) (h0 : x0.val.ok = true) : Safe (@F.expr_lazy_op_2_1_1 x0) := by
  apply safe
  exact node (k:="expr_lazy_op_2_1") (xs:=[x0.val]) r255 (by simp [h0])
theorem total_expr_literal_1 (x0 : E .t_literal) (h0 : x0.val.ok = true) : Safe (@F.expr_literal_1 x0) := by
  apply safe
  exact node (k:="expr_literal") (xs:=[x0.val]) r256 (by simp [h0])
theorem total_expr_member_2 (x0 : E .t_expr) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_member_2 x0 x1) := by
  apply safe
  exact node (k:="expr_member") (xs:=[x0.val, x1.val]) r257 (by simp [h0, h1])
theorem total_expr_new_2 (x0 : E .t_expr) (x1 : E (.seq .t_expr)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_new_2 x0 x1) := by
  apply safe
  exact node (k:="expr_new") (xs:=[x0.val, x1.val]) r258 (by simp [h0, h1])
theorem total_expr_new_1_2 (x0 : E (.reply .t_value)) (x1 : E (.seq .t_expr)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_new_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_new_1") (xs:=[x0.val, x1.val]) r259 (by simp [h0, h1])
theorem total_expr_new_2_2 (x0 : E .t_value) (x1 : E (.reply (.seq .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_new_2_2 x0 x1) := by
  apply safe
  exact node (k:="expr_new_2") (xs:=[x0.val, x1.val]) r260 (by simp [h0, h1])
theorem total_expr_object_1 (x0 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) : Safe (@F.expr_object_1 x0) := by
  apply safe
  exact node (k:="expr_object") (xs:=[x0.val]) r261 (by simp [h0])
theorem total_expr_object_0_2 (x0 : E .t_out) (x1 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_object_0_2 x0 x1) := by
  apply safe
  exact node (k:="expr_object_0") (xs:=[x0.val, x1.val]) r262 (by simp [h0, h1])
theorem total_expr_object_1_2 (x0 : E .t_object_loc) (x1 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_object_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_object_1") (xs:=[x0.val, x1.val]) r263 (by simp [h0, h1])
theorem total_expr_object_2_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_propbody) (x3 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_object_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_object_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r264 (by simp [h0, h1, h2, h3])
theorem total_expr_object_3_get_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (x3 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_object_3_get_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_object_3_get") (xs:=[x0.val, x1.val, x2.val, x3.val]) r265 (by simp [h0, h1, h2, h3])
theorem total_expr_object_3_set_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (x3 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_object_3_set_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_object_3_set") (xs:=[x0.val, x1.val, x2.val, x3.val]) r266 (by simp [h0, h1, h2, h3])
theorem total_expr_object_3_val_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_value)) (x3 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_object_3_val_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_object_3_val") (xs:=[x0.val, x1.val, x2.val, x3.val]) r267 (by simp [h0, h1, h2, h3])
theorem total_expr_object_4_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E (.seq (.pair .t_propname .t_propbody))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.expr_object_4_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="expr_object_4") (xs:=[x0.val, x1.val, x2.val, x3.val]) r268 (by simp [h0, h1, h2, h3])
theorem total_expr_object_5_3 (x0 : E .t_object_loc) (x1 : E (.seq (.pair .t_propname .t_propbody))) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_object_5_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_object_5") (xs:=[x0.val, x1.val, x2.val]) r269 (by simp [h0, h1, h2])
theorem total_expr_prepost_1_2 (x0 : E .t_unary_op) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_prepost_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_prepost_1") (xs:=[x0.val, x1.val]) r270 (by simp [h0, h1])
theorem total_expr_prepost_2_3 (x0 : E .t_unary_op) (x1 : E .t_res) (x2 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_prepost_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_prepost_2") (xs:=[x0.val, x1.val, x2.val]) r271 (by simp [h0, h1, h2])
theorem total_expr_prepost_3_3 (x0 : E .t_unary_op) (x1 : E .t_res) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_prepost_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_prepost_3") (xs:=[x0.val, x1.val, x2.val]) r272 (by simp [h0, h1, h2])
theorem total_expr_prepost_4_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_prepost_4_2 x0 x1) := by
  apply safe
  exact node (k:="expr_prepost_4") (xs:=[x0.val, x1.val]) r273 (by simp [h0, h1])
theorem total_expr_puremath_op_1_2 (x0 : E .t_math) (x1 : E (.reply (.pair .t_value .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_puremath_op_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_puremath_op_1") (xs:=[x0.val, x1.val]) r274 (by simp [h0, h1])
theorem total_expr_shift_op_1_3 (x0 : E .t_bits) (x1 : E (.reply .t_int)) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_shift_op_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_shift_op_1") (xs:=[x0.val, x1.val, x2.val]) r275 (by simp [h0, h1, h2])
theorem total_expr_shift_op_2_3 (x0 : E .t_bits) (x1 : E .t_int) (x2 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.expr_shift_op_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="expr_shift_op_2") (xs:=[x0.val, x1.val, x2.val]) r276 (by simp [h0, h1, h2])
theorem total_expr_this_0 : Safe (@F.expr_this_0) := by
  apply safe
  exact node (k:="expr_this") (xs:=[]) r277 (rfl)
theorem total_expr_typeof_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.expr_typeof_1_1 x0) := by
  apply safe
  exact node (k:="expr_typeof_1") (xs:=[x0.val]) r278 (by simp [h0])
theorem total_expr_typeof_2_1 (x0 : E (.reply .t_value)) (h0 : x0.val.ok = true) : Safe (@F.expr_typeof_2_1 x0) := by
  apply safe
  exact node (k:="expr_typeof_2") (xs:=[x0.val]) r279 (by simp [h0])
theorem total_expr_unary_op_2 (x0 : E .t_unary_op) (x1 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_unary_op_2 x0 x1) := by
  apply safe
  exact node (k:="expr_unary_op") (xs:=[x0.val, x1.val]) r280 (by simp [h0, h1])
theorem total_expr_unary_op_1_2 (x0 : E .t_unary_op) (x1 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_unary_op_1_2 x0 x1) := by
  apply safe
  exact node (k:="expr_unary_op_1") (xs:=[x0.val, x1.val]) r281 (by simp [h0, h1])
theorem total_expr_unary_op_2_2 (x0 : E .t_unary_op) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.expr_unary_op_2_2 x0 x1) := by
  apply safe
  exact node (k:="expr_unary_op_2") (xs:=[x0.val, x1.val]) r282 (by simp [h0, h1])
theorem total_expr_unary_op_bitwise_not_1_1 (x0 : E (.reply .t_int)) (h0 : x0.val.ok = true) : Safe (@F.expr_unary_op_bitwise_not_1_1 x0) := by
  apply safe
  exact node (k:="expr_unary_op_bitwise_not_1") (xs:=[x0.val]) r283 (by simp [h0])
theorem total_expr_unary_op_neg_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.expr_unary_op_neg_1_1 x0) := by
  apply safe
  exact node (k:="expr_unary_op_neg_1") (xs:=[x0.val]) r284 (by simp [h0])
theorem total_expr_unary_op_not_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.expr_unary_op_not_1_1 x0) := by
  apply safe
  exact node (k:="expr_unary_op_not_1") (xs:=[x0.val]) r285 (by simp [h0])
theorem total_full_descriptor_undef_0 : Safe (@F.full_descriptor_undef_0) := by
  apply safe
  exact node (k:="full_descriptor_undef") (xs:=[]) r288 (rfl)
theorem total_funcbody_intro_2 (x0 : E .t_prog) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.funcbody_intro_2 x0 x1) := by
  apply safe
  exact node (k:="funcbody_intro") (xs:=[x0.val, x1.val]) r290 (by simp [h0, h1])
theorem total_javascript_1_2 (x0 : E .t_out) (x1 : E .t_prog) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.javascript_1_2 x0 x1) := by
  apply safe
  exact node (k:="javascript_1") (xs:=[x0.val, x1.val]) r302 (by simp [h0, h1])
theorem total_label_string_1 (x0 : E .t_string) (h0 : x0.val.ok = true) : Safe (@F.label_string_1 x0) := by
  apply safe
  exact node (k:="label_string") (xs:=[x0.val]) r303 (by simp [h0])
theorem total_literal_string_1 (x0 : E .t_string) (h0 : x0.val.ok = true) : Safe (@F.literal_string_1 x0) := by
  apply safe
  exact node (k:="literal_string") (xs:=[x0.val]) r308 (by simp [h0])
theorem total_mutability_deletable_0 : Safe (@F.mutability_deletable_0) := by
  apply safe
  exact node (k:="mutability_deletable") (xs:=[]) r310 (rfl)
theorem total_mutability_immutable_0 : Safe (@F.mutability_immutable_0) := by
  apply safe
  exact node (k:="mutability_immutable") (xs:=[]) r311 (rfl)
theorem total_mutability_uninitialized_immutable_0 : Safe (@F.mutability_uninitialized_immutable_0) := by
  apply safe
  exact node (k:="mutability_uninitialized_immutable") (xs:=[]) r314 (rfl)
theorem total_native_error_range_0 : Safe (@F.native_error_range_0) := by
  apply safe
  exact node (k:="native_error_range") (xs:=[]) r315 (rfl)
theorem total_native_error_ref_0 : Safe (@F.native_error_ref_0) := by
  apply safe
  exact node (k:="native_error_ref") (xs:=[]) r316 (rfl)
theorem total_native_error_syntax_0 : Safe (@F.native_error_syntax_0) := by
  apply safe
  exact node (k:="native_error_syntax") (xs:=[]) r317 (rfl)
theorem total_native_error_type_0 : Safe (@F.native_error_type_0) := by
  apply safe
  exact node (k:="native_error_type") (xs:=[]) r318 (rfl)
theorem total_prealloc_array_0 : Safe (@F.prealloc_array_0) := by
  apply safe
  exact preRoute r382 (by decide +kernel)
theorem total_prealloc_array_is_array_0 : Safe (@F.prealloc_array_is_array_0) := by
  apply safe
  exact preRoute r383 (by decide +kernel)
theorem total_prealloc_array_proto_0 : Safe (@F.prealloc_array_proto_0) := by
  apply safe
  exact preRoute r384 (by decide +kernel)
theorem total_prealloc_array_proto_join_0 : Safe (@F.prealloc_array_proto_join_0) := by
  apply safe
  exact preRoute r385 (by decide +kernel)
theorem total_prealloc_array_proto_pop_0 : Safe (@F.prealloc_array_proto_pop_0) := by
  apply safe
  exact preRoute r386 (by decide +kernel)
theorem total_prealloc_array_proto_push_0 : Safe (@F.prealloc_array_proto_push_0) := by
  apply safe
  exact preRoute r387 (by decide +kernel)
theorem total_prealloc_array_proto_to_string_0 : Safe (@F.prealloc_array_proto_to_string_0) := by
  apply safe
  exact preRoute r388 (by decide +kernel)
theorem total_prealloc_bool_0 : Safe (@F.prealloc_bool_0) := by
  apply safe
  exact preRoute r389 (by decide +kernel)
theorem total_prealloc_bool_proto_0 : Safe (@F.prealloc_bool_proto_0) := by
  apply safe
  exact preRoute r390 (by decide +kernel)
theorem total_prealloc_bool_proto_to_string_0 : Safe (@F.prealloc_bool_proto_to_string_0) := by
  apply safe
  exact preRoute r391 (by decide +kernel)
theorem total_prealloc_bool_proto_value_of_0 : Safe (@F.prealloc_bool_proto_value_of_0) := by
  apply safe
  exact preRoute r392 (by decide +kernel)
theorem total_prealloc_error_0 : Safe (@F.prealloc_error_0) := by
  apply safe
  exact preRoute r393 (by decide +kernel)
theorem total_prealloc_error_proto_0 : Safe (@F.prealloc_error_proto_0) := by
  apply safe
  exact preRoute r394 (by decide +kernel)
theorem total_prealloc_error_proto_to_string_0 : Safe (@F.prealloc_error_proto_to_string_0) := by
  apply safe
  exact preRoute r395 (by decide +kernel)
theorem total_prealloc_function_proto_0 : Safe (@F.prealloc_function_proto_0) := by
  apply safe
  exact preRoute r396 (by decide +kernel)
theorem total_prealloc_function_proto_apply_0 : Safe (@F.prealloc_function_proto_apply_0) := by
  apply safe
  exact preRoute r397 (by decide +kernel)
theorem total_prealloc_function_proto_bind_0 : Safe (@F.prealloc_function_proto_bind_0) := by
  apply safe
  exact preRoute r398 (by decide +kernel)
theorem total_prealloc_function_proto_call_0 : Safe (@F.prealloc_function_proto_call_0) := by
  apply safe
  exact preRoute r399 (by decide +kernel)
theorem total_prealloc_function_proto_to_string_0 : Safe (@F.prealloc_function_proto_to_string_0) := by
  apply safe
  exact preRoute r400 (by decide +kernel)
theorem total_prealloc_global_0 : Safe (@F.prealloc_global_0) := by
  apply safe
  exact preRoute r401 (by decide +kernel)
theorem total_prealloc_global_eval_0 : Safe (@F.prealloc_global_eval_0) := by
  apply safe
  exact preRoute r402 (by decide +kernel)
theorem total_prealloc_global_is_finite_0 : Safe (@F.prealloc_global_is_finite_0) := by
  apply safe
  exact preRoute r403 (by decide +kernel)
theorem total_prealloc_global_is_nan_0 : Safe (@F.prealloc_global_is_nan_0) := by
  apply safe
  exact preRoute r404 (by decide +kernel)
theorem total_prealloc_number_0 : Safe (@F.prealloc_number_0) := by
  apply safe
  exact preRoute r407 (by decide +kernel)
theorem total_prealloc_number_proto_0 : Safe (@F.prealloc_number_proto_0) := by
  apply safe
  exact preRoute r408 (by decide +kernel)
theorem total_prealloc_number_proto_value_of_0 : Safe (@F.prealloc_number_proto_value_of_0) := by
  apply safe
  exact preRoute r409 (by decide +kernel)
theorem total_prealloc_object_0 : Safe (@F.prealloc_object_0) := by
  apply safe
  exact preRoute r410 (by decide +kernel)
theorem total_prealloc_object_create_0 : Safe (@F.prealloc_object_create_0) := by
  apply safe
  exact preRoute r411 (by decide +kernel)
theorem total_prealloc_object_define_prop_0 : Safe (@F.prealloc_object_define_prop_0) := by
  apply safe
  exact preRoute r412 (by decide +kernel)
theorem total_prealloc_object_define_props_0 : Safe (@F.prealloc_object_define_props_0) := by
  apply safe
  exact preRoute r413 (by decide +kernel)
theorem total_prealloc_object_freeze_0 : Safe (@F.prealloc_object_freeze_0) := by
  apply safe
  exact preRoute r414 (by decide +kernel)
theorem total_prealloc_object_get_own_prop_descriptor_0 : Safe (@F.prealloc_object_get_own_prop_descriptor_0) := by
  apply safe
  exact preRoute r415 (by decide +kernel)
theorem total_prealloc_object_get_proto_of_0 : Safe (@F.prealloc_object_get_proto_of_0) := by
  apply safe
  exact preRoute r416 (by decide +kernel)
theorem total_prealloc_object_is_extensible_0 : Safe (@F.prealloc_object_is_extensible_0) := by
  apply safe
  exact preRoute r417 (by decide +kernel)
theorem total_prealloc_object_is_frozen_0 : Safe (@F.prealloc_object_is_frozen_0) := by
  apply safe
  exact preRoute r418 (by decide +kernel)
theorem total_prealloc_object_is_sealed_0 : Safe (@F.prealloc_object_is_sealed_0) := by
  apply safe
  exact preRoute r419 (by decide +kernel)
theorem total_prealloc_object_prevent_extensions_0 : Safe (@F.prealloc_object_prevent_extensions_0) := by
  apply safe
  exact preRoute r420 (by decide +kernel)
theorem total_prealloc_object_proto_0 : Safe (@F.prealloc_object_proto_0) := by
  apply safe
  exact preRoute r421 (by decide +kernel)
theorem total_prealloc_object_proto_has_own_prop_0 : Safe (@F.prealloc_object_proto_has_own_prop_0) := by
  apply safe
  exact preRoute r422 (by decide +kernel)
theorem total_prealloc_object_proto_is_prototype_of_0 : Safe (@F.prealloc_object_proto_is_prototype_of_0) := by
  apply safe
  exact preRoute r423 (by decide +kernel)
theorem total_prealloc_object_proto_prop_is_enumerable_0 : Safe (@F.prealloc_object_proto_prop_is_enumerable_0) := by
  apply safe
  exact preRoute r424 (by decide +kernel)
theorem total_prealloc_object_proto_to_string_0 : Safe (@F.prealloc_object_proto_to_string_0) := by
  apply safe
  exact preRoute r425 (by decide +kernel)
theorem total_prealloc_object_proto_value_of_0 : Safe (@F.prealloc_object_proto_value_of_0) := by
  apply safe
  exact preRoute r426 (by decide +kernel)
theorem total_prealloc_object_seal_0 : Safe (@F.prealloc_object_seal_0) := by
  apply safe
  exact preRoute r427 (by decide +kernel)
theorem total_prealloc_string_0 : Safe (@F.prealloc_string_0) := by
  apply safe
  exact preRoute r428 (by decide +kernel)
theorem total_prealloc_string_proto_0 : Safe (@F.prealloc_string_proto_0) := by
  apply safe
  exact preRoute r429 (by decide +kernel)
theorem total_prealloc_string_proto_to_string_0 : Safe (@F.prealloc_string_proto_to_string_0) := by
  apply safe
  exact preRoute r430 (by decide +kernel)
theorem total_prealloc_string_proto_value_of_0 : Safe (@F.prealloc_string_proto_value_of_0) := by
  apply safe
  exact preRoute r431 (by decide +kernel)
theorem total_prealloc_throw_type_error_0 : Safe (@F.prealloc_throw_type_error_0) := by
  apply safe
  exact preRoute r432 (by decide +kernel)
theorem total_preftype_number_0 : Safe (@F.preftype_number_0) := by
  apply safe
  exact node (k:="preftype_number") (xs:=[]) r433 (rfl)
theorem total_preftype_string_0 : Safe (@F.preftype_string_0) := by
  apply safe
  exact node (k:="preftype_string") (xs:=[]) r434 (rfl)
theorem total_prog_1_2 (x0 : E .t_out) (x1 : E .t_element) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.prog_1_2 x0 x1) := by
  apply safe
  exact node (k:="prog_1") (xs:=[x0.val, x1.val]) r442 (by simp [h0, h1])
theorem total_prog_2_2 (x0 : E .t_resvalue) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.prog_2_2 x0 x1) := by
  apply safe
  exact node (k:="prog_2") (xs:=[x0.val, x1.val]) r443 (by simp [h0, h1])
theorem total_prog_intro_2 (x0 : E .t_bool) (x1 : E (.seq .t_element)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.prog_intro_2 x0 x1) := by
  apply safe
  exact node (k:="prog_intro") (xs:=[x0.val, x1.val]) r445 (by simp [h0, h1])
theorem total_propbody_get_1 (x0 : E .t_funcbody) (h0 : x0.val.ok = true) : Safe (@F.propbody_get_1 x0) := by
  apply safe
  exact node (k:="propbody_get") (xs:=[x0.val]) r448 (by simp [h0])
theorem total_propbody_set_2 (x0 : E (.seq .t_string)) (x1 : E .t_funcbody) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.propbody_set_2 x0 x1) := by
  apply safe
  exact node (k:="propbody_set") (xs:=[x0.val, x1.val]) r449 (by simp [h0, h1])
theorem total_propbody_val_1 (x0 : E .t_expr) (h0 : x0.val.ok = true) : Safe (@F.propbody_val_1 x0) := by
  apply safe
  exact node (k:="propbody_val") (xs:=[x0.val]) r450 (by simp [h0])
theorem total_ref_base_type_env_loc_1 (x0 : E .t_env_loc) (h0 : x0.val.ok = true) : Safe (@F.ref_base_type_env_loc_1 x0) := by
  apply safe
  exact node (k:="ref_base_type_env_loc") (xs:=[x0.val]) r454 (by simp [h0])
theorem total_ref_base_type_value_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.ref_base_type_value_1 x0) := by
  apply safe
  exact node (k:="ref_base_type_value") (xs:=[x0.val]) r455 (by simp [h0])
theorem total_restype_break_0 : Safe (@F.restype_break_0) := by
  apply safe
  exact node (k:="restype_break") (xs:=[]) r478 (rfl)
theorem total_restype_continue_0 : Safe (@F.restype_continue_0) := by
  apply safe
  exact node (k:="restype_continue") (xs:=[]) r479 (rfl)
theorem total_restype_normal_0 : Safe (@F.restype_normal_0) := by
  apply safe
  exact node (k:="restype_normal") (xs:=[]) r480 (rfl)
theorem total_restype_throw_0 : Safe (@F.restype_throw_0) := by
  apply safe
  exact node (k:="restype_throw") (xs:=[]) r481 (rfl)
theorem total_resvalue_empty_0 : Safe (@F.resvalue_empty_0) := by
  apply safe
  exact node (k:="resvalue_empty") (xs:=[]) r482 (rfl)
theorem total_spec_args_obj_define_own_prop_1_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_args_obj_define_own_prop_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_args_obj_define_own_prop_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r488 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_args_obj_define_own_prop_2_7 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_full_descriptor) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_args_obj_define_own_prop_2_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_args_obj_define_own_prop_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r489 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_args_obj_define_own_prop_3_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_args_obj_define_own_prop_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_args_obj_define_own_prop_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r490 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_args_obj_define_own_prop_4_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_object_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_args_obj_define_own_prop_4_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_args_obj_define_own_prop_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r491 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_args_obj_define_own_prop_5_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_args_obj_define_own_prop_5_1 x0) := by
  apply safe
  exact node (k:="spec_args_obj_define_own_prop_5") (xs:=[x0.val]) r492 (by simp [h0])
theorem total_spec_args_obj_define_own_prop_6_0 : Safe (@F.spec_args_obj_define_own_prop_6_0) := by
  apply safe
  exact node (k:="spec_args_obj_define_own_prop_6") (xs:=[]) r493 (rfl)
theorem total_spec_args_obj_delete_1_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_args_obj_delete_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_args_obj_delete_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r494 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_args_obj_delete_2_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_full_descriptor) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_args_obj_delete_2_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_args_obj_delete_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r495 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_args_obj_delete_3_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_args_obj_delete_3_1 x0) := by
  apply safe
  exact node (k:="spec_args_obj_delete_3") (xs:=[x0.val]) r496 (by simp [h0])
theorem total_spec_args_obj_delete_4_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.spec_args_obj_delete_4_1 x0) := by
  apply safe
  exact node (k:="spec_args_obj_delete_4") (xs:=[x0.val]) r497 (by simp [h0])
theorem total_spec_args_obj_get_1_5 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_object_loc) (x4 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_args_obj_get_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_args_obj_get_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r498 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_args_obj_get_own_prop_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_args_obj_get_own_prop_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_args_obj_get_own_prop_1") (xs:=[x0.val, x1.val, x2.val]) r499 (by simp [h0, h1, h2])
theorem total_spec_args_obj_get_own_prop_2_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_object_loc) (x3 : E .t_full_descriptor) (x4 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_args_obj_get_own_prop_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_args_obj_get_own_prop_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r500 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_args_obj_get_own_prop_3_2 (x0 : E .t_full_descriptor) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_args_obj_get_own_prop_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_args_obj_get_own_prop_3") (xs:=[x0.val, x1.val]) r501 (by simp [h0, h1])
theorem total_spec_args_obj_get_own_prop_4_1 (x0 : E .t_full_descriptor) (h0 : x0.val.ok = true) : Safe (@F.spec_args_obj_get_own_prop_4_1 x0) := by
  apply safe
  exact node (k:="spec_args_obj_get_own_prop_4") (xs:=[x0.val]) r502 (by simp [h0])
theorem total_spec_arguments_object_map_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_arguments_object_map_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_arguments_object_map") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r503 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_arguments_object_map_1_6 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_arguments_object_map_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_arguments_object_map_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r504 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_arguments_object_map_2_8 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) : Safe (@F.spec_arguments_object_map_2_8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  apply safe
  exact node (k:="spec_arguments_object_map_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val]) r505 (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
theorem total_spec_arguments_object_map_3_9 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) (h8 : x8.val.ok = true) : Safe (@F.spec_arguments_object_map_3_9 x0 x1 x2 x3 x4 x5 x6 x7 x8) := by
  apply safe
  exact node (k:="spec_arguments_object_map_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val]) r506 (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8])
theorem total_spec_arguments_object_map_4_9 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) (h8 : x8.val.ok = true) : Safe (@F.spec_arguments_object_map_4_9 x0 x1 x2 x3 x4 x5 x6 x7 x8) := by
  apply safe
  exact node (k:="spec_arguments_object_map_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val]) r507 (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8])
theorem total_spec_arguments_object_map_5_10 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_string) (x9 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) (h8 : x8.val.ok = true) (h9 : x9.val.ok = true) : Safe (@F.spec_arguments_object_map_5_10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) := by
  apply safe
  exact node (k:="spec_arguments_object_map_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val, x9.val]) r508 (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9])
theorem total_spec_arguments_object_map_6_10 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_object_loc) (x9 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) (h8 : x8.val.ok = true) (h9 : x9.val.ok = true) : Safe (@F.spec_arguments_object_map_6_10 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) := by
  apply safe
  exact node (k:="spec_arguments_object_map_6") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val, x9.val]) r509 (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9])
theorem total_spec_arguments_object_map_7_9 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E (.seq .t_string)) (x7 : E .t_int) (x8 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) (h8 : x8.val.ok = true) : Safe (@F.spec_arguments_object_map_7_9 x0 x1 x2 x3 x4 x5 x6 x7 x8) := by
  apply safe
  exact node (k:="spec_arguments_object_map_7") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val, x8.val]) r510 (by simp [h0, h1, h2, h3, h4, h5, h6, h7, h8])
theorem total_spec_arguments_object_map_8_3 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_arguments_object_map_8_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_arguments_object_map_8") (xs:=[x0.val, x1.val, x2.val]) r511 (by simp [h0, h1, h2])
theorem total_spec_binding_inst_4 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_binding_inst_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_binding_inst") (xs:=[x0.val, x1.val, x2.val, x3.val]) r512 (by simp [h0, h1, h2, h3])
theorem total_spec_binding_inst_1_5 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_value)) (x4 : E .t_env_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_binding_inst_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_binding_inst_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r513 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_binding_inst_2_7 (x0 : E .t_codetype) (x1 : E .t_object_loc) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_env_loc) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_binding_inst_2_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_binding_inst_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r514 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_binding_inst_3_6 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_env_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r515 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_4_8 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_bool) (x6 : E .t_env_loc) (x7 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) : Safe (@F.spec_binding_inst_4_8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  apply safe
  exact node (k:="spec_binding_inst_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val]) r516 (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
theorem total_spec_binding_inst_5_7 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_bool) (x6 : E .t_env_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_binding_inst_5_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_binding_inst_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r517 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_binding_inst_6_8 (x0 : E .t_codetype) (x1 : E (.opt .t_object_loc)) (x2 : E .t_prog) (x3 : E (.seq .t_string)) (x4 : E (.seq .t_value)) (x5 : E .t_bool) (x6 : E .t_env_loc) (x7 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) : Safe (@F.spec_binding_inst_6_8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  apply safe
  exact node (k:="spec_binding_inst_6") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val]) r518 (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
theorem total_spec_binding_inst_7_4 (x0 : E .t_prog) (x1 : E .t_bool) (x2 : E .t_env_loc) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_binding_inst_7_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_binding_inst_7") (xs:=[x0.val, x1.val, x2.val, x3.val]) r519 (by simp [h0, h1, h2, h3])
theorem total_spec_binding_inst_8_3 (x0 : E .t_prog) (x1 : E .t_bool) (x2 : E .t_env_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_binding_inst_8_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_binding_inst_8") (xs:=[x0.val, x1.val, x2.val]) r520 (by simp [h0, h1, h2])
theorem total_spec_binding_inst_arg_obj_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E .t_env_loc) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_binding_inst_arg_obj_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_binding_inst_arg_obj") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r521 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_binding_inst_arg_obj_1_3 (x0 : E .t_env_loc) (x1 : E .t_bool) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_binding_inst_arg_obj_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_binding_inst_arg_obj_1") (xs:=[x0.val, x1.val, x2.val]) r522 (by simp [h0, h1, h2])
theorem total_spec_binding_inst_arg_obj_2_3 (x0 : E .t_env_loc) (x1 : E .t_object_loc) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_binding_inst_arg_obj_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_binding_inst_arg_obj_2") (xs:=[x0.val, x1.val, x2.val]) r523 (by simp [h0, h1, h2])
theorem total_spec_binding_inst_formal_params_4 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E (.seq .t_string)) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_binding_inst_formal_params_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_binding_inst_formal_params") (xs:=[x0.val, x1.val, x2.val, x3.val]) r524 (by simp [h0, h1, h2, h3])
theorem total_spec_binding_inst_formal_params_1_7 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E .t_bool) (x5 : E .t_value) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_binding_inst_formal_params_1_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_binding_inst_formal_params_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r525 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_binding_inst_formal_params_2_7 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E .t_bool) (x5 : E .t_value) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_binding_inst_formal_params_2_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_binding_inst_formal_params_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r526 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_binding_inst_formal_params_3_6 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E .t_bool) (x5 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_formal_params_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_formal_params_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r527 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_formal_params_4_5 (x0 : E (.seq .t_value)) (x1 : E .t_env_loc) (x2 : E (.seq .t_string)) (x3 : E .t_bool) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_binding_inst_formal_params_4_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_binding_inst_formal_params_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r528 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_binding_inst_function_decls_4 (x0 : E .t_env_loc) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls") (xs:=[x0.val, x1.val, x2.val, x3.val]) r529 (by simp [h0, h1, h2, h3])
theorem total_spec_binding_inst_function_decls_1_6 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_bool) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r530 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_function_decls_2_7 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_bool) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_2_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r531 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_binding_inst_function_decls_3_6 (x0 : E .t_funcdecl) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_bool) (x5 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r532 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_function_decls_3a_6 (x0 : E .t_funcdecl) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_bool) (x5 : E .t_full_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_3a_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_3a") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r533 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_function_decls_4_7 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_bool) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_4_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r534 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_binding_inst_function_decls_5_6 (x0 : E .t_env_loc) (x1 : E .t_funcdecl) (x2 : E (.seq .t_funcdecl)) (x3 : E .t_bool) (x4 : E .t_object_loc) (x5 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_5_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r535 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_function_decls_6_5 (x0 : E .t_env_loc) (x1 : E (.seq .t_funcdecl)) (x2 : E .t_bool) (x3 : E .t_bool) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_binding_inst_function_decls_6_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_binding_inst_function_decls_6") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r536 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_binding_inst_var_decls_4 (x0 : E .t_env_loc) (x1 : E (.seq .t_string)) (x2 : E .t_bool) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_binding_inst_var_decls_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_binding_inst_var_decls") (xs:=[x0.val, x1.val, x2.val, x3.val]) r537 (by simp [h0, h1, h2, h3])
theorem total_spec_binding_inst_var_decls_1_6 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E .t_bool) (x4 : E .t_bool) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_binding_inst_var_decls_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_binding_inst_var_decls_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r538 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_binding_inst_var_decls_2_5 (x0 : E .t_env_loc) (x1 : E (.seq .t_string)) (x2 : E .t_bool) (x3 : E .t_bool) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_binding_inst_var_decls_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_binding_inst_var_decls_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r539 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_build_error_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_build_error_2 x0 x1) := by
  apply safe
  exact node (k:="spec_build_error") (xs:=[x0.val, x1.val]) r540 (by simp [h0, h1])
theorem total_spec_build_error_1_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_build_error_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_build_error_1") (xs:=[x0.val, x1.val]) r541 (by simp [h0, h1])
theorem total_spec_build_error_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_build_error_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_build_error_2") (xs:=[x0.val, x1.val]) r542 (by simp [h0, h1])
theorem total_spec_call_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call") (xs:=[x0.val, x1.val, x2.val]) r543 (by simp [h0, h1, h2])
theorem total_spec_call_1_4 (x0 : E .t_call) (x1 : E .t_object_loc) (x2 : E .t_value) (x3 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r544 (by simp [h0, h1, h2, h3])
theorem total_spec_call_array_is_array_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_is_array_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_is_array_1") (xs:=[x0.val]) r545 (by simp [h0])
theorem total_spec_call_array_is_array_2_3_1 (x0 : E .t_string) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_is_array_2_3_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_is_array_2_3") (xs:=[x0.val]) r546 (by simp [h0])
theorem total_spec_call_array_new_1_1 (x0 : E (.seq .t_value)) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_new_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_new_1") (xs:=[x0.val]) r547 (by simp [h0])
theorem total_spec_call_array_new_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_new_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_new_2") (xs:=[x0.val, x1.val]) r548 (by simp [h0, h1])
theorem total_spec_call_array_new_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_new_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_new_3") (xs:=[x0.val, x1.val, x2.val]) r549 (by simp [h0, h1, h2])
theorem total_spec_call_array_new_single_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_new_single_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_new_single_1") (xs:=[x0.val]) r550 (by simp [h0])
theorem total_spec_call_array_new_single_2_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_new_single_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_new_single_2") (xs:=[x0.val, x1.val]) r551 (by simp [h0, h1])
theorem total_spec_call_array_new_single_3_3 (x0 : E .t_object_loc) (x1 : E .t_number) (x2 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_new_single_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_new_single_3") (xs:=[x0.val, x1.val, x2.val]) r552 (by simp [h0, h1, h2])
theorem total_spec_call_array_new_single_4_2 (x0 : E .t_object_loc) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_new_single_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_new_single_4") (xs:=[x0.val, x1.val]) r553 (by simp [h0, h1])
theorem total_spec_call_array_proto_join_2 (x0 : E .t_out) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_join_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_join") (xs:=[x0.val, x1.val]) r554 (by simp [h0, h1])
theorem total_spec_call_array_proto_join_1_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_join_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_1") (xs:=[x0.val, x1.val, x2.val]) r555 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_join_2_3 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_join_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_2") (xs:=[x0.val, x1.val, x2.val]) r556 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_join_3_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_join_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_3") (xs:=[x0.val, x1.val, x2.val]) r557 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_join_4_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_join_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_4") (xs:=[x0.val, x1.val, x2.val]) r558 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_join_5_4 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_string) (x3 : E (.reply .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_array_proto_join_5_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_5") (xs:=[x0.val, x1.val, x2.val, x3.val]) r559 (by simp [h0, h1, h2, h3])
theorem total_spec_call_array_proto_join_elements_5 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_string) (x4 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_call_array_proto_join_elements_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_elements") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r560 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_call_array_proto_join_elements_1_5 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_string) (x4 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_call_array_proto_join_elements_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_elements_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r561 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_call_array_proto_join_elements_2_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_string) (x4 : E .t_string) (x5 : E (.reply .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_call_array_proto_join_elements_2_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_elements_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r562 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_call_array_proto_join_vtsfj_2 (x0 : E .t_object_loc) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_join_vtsfj_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_vtsfj") (xs:=[x0.val, x1.val]) r563 (by simp [h0, h1])
theorem total_spec_call_array_proto_join_vtsfj_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_join_vtsfj_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_vtsfj_1") (xs:=[x0.val, x1.val]) r564 (by simp [h0, h1])
theorem total_spec_call_array_proto_join_vtsfj_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_join_vtsfj_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_vtsfj_2") (xs:=[x0.val, x1.val]) r565 (by simp [h0, h1])
theorem total_spec_call_array_proto_join_vtsfj_3_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_proto_join_vtsfj_3_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_proto_join_vtsfj_3") (xs:=[x0.val]) r566 (by simp [h0])
theorem total_spec_call_array_proto_pop_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_proto_pop_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_1") (xs:=[x0.val]) r567 (by simp [h0])
theorem total_spec_call_array_proto_pop_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_pop_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_2") (xs:=[x0.val, x1.val]) r568 (by simp [h0, h1])
theorem total_spec_call_array_proto_pop_3_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3") (xs:=[x0.val, x1.val]) r569 (by simp [h0, h1])
theorem total_spec_call_array_proto_pop_3_empty_1_1 (x0 : E .t_object_loc) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_empty_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_empty_1") (xs:=[x0.val]) r570 (by simp [h0])
theorem total_spec_call_array_proto_pop_3_empty_2_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_empty_2_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_empty_2") (xs:=[x0.val]) r571 (by simp [h0])
theorem total_spec_call_array_proto_pop_3_nonempty_1_2 (x0 : E .t_object_loc) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_nonempty_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_nonempty_1") (xs:=[x0.val, x1.val]) r572 (by simp [h0, h1])
theorem total_spec_call_array_proto_pop_3_nonempty_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_nonempty_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_nonempty_2") (xs:=[x0.val, x1.val]) r573 (by simp [h0, h1])
theorem total_spec_call_array_proto_pop_3_nonempty_3_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_nonempty_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_nonempty_3") (xs:=[x0.val, x1.val, x2.val]) r574 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_pop_3_nonempty_4_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_value) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_nonempty_4_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_nonempty_4") (xs:=[x0.val, x1.val, x2.val, x3.val]) r575 (by simp [h0, h1, h2, h3])
theorem total_spec_call_array_proto_pop_3_nonempty_5_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_pop_3_nonempty_5_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_pop_3_nonempty_5") (xs:=[x0.val, x1.val]) r576 (by simp [h0, h1])
theorem total_spec_call_array_proto_push_1_2 (x0 : E .t_out) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_push_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_1") (xs:=[x0.val, x1.val]) r577 (by simp [h0, h1])
theorem total_spec_call_array_proto_push_2_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_push_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_2") (xs:=[x0.val, x1.val, x2.val]) r578 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_push_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_push_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_3") (xs:=[x0.val, x1.val, x2.val]) r579 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_push_4_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_array_proto_push_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_4") (xs:=[x0.val, x1.val, x2.val]) r580 (by simp [h0, h1, h2])
theorem total_spec_call_array_proto_push_4_nonempty_1_4 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (x3 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_array_proto_push_4_nonempty_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_4_nonempty_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r581 (by simp [h0, h1, h2, h3])
theorem total_spec_call_array_proto_push_4_nonempty_2_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (x3 : E .t_value) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_call_array_proto_push_4_nonempty_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_4_nonempty_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r582 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_call_array_proto_push_4_nonempty_3_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_int) (x3 : E .t_value) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_call_array_proto_push_4_nonempty_3_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_4_nonempty_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r583 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_call_array_proto_push_5_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_push_5_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_5") (xs:=[x0.val, x1.val]) r584 (by simp [h0, h1])
theorem total_spec_call_array_proto_push_6_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_push_6_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_push_6") (xs:=[x0.val, x1.val]) r585 (by simp [h0, h1])
theorem total_spec_call_array_proto_to_string_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_array_proto_to_string_1 x0) := by
  apply safe
  exact node (k:="spec_call_array_proto_to_string") (xs:=[x0.val]) r586 (by simp [h0])
theorem total_spec_call_array_proto_to_string_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_array_proto_to_string_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_array_proto_to_string_1") (xs:=[x0.val, x1.val]) r587 (by simp [h0, h1])
theorem total_spec_call_default_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_default_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_default") (xs:=[x0.val, x1.val, x2.val]) r588 (by simp [h0, h1, h2])
theorem total_spec_call_default_1_1 (x0 : E .t_object_loc) (h0 : x0.val.ok = true) : Safe (@F.spec_call_default_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_default_1") (xs:=[x0.val]) r589 (by simp [h0])
theorem total_spec_call_default_2_1 (x0 : E (.opt .t_funcbody)) (h0 : x0.val.ok = true) : Safe (@F.spec_call_default_2_1 x0) := by
  apply safe
  exact node (k:="spec_call_default_2") (xs:=[x0.val]) r590 (by simp [h0])
theorem total_spec_call_default_3_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_default_3_1 x0) := by
  apply safe
  exact node (k:="spec_call_default_3") (xs:=[x0.val]) r591 (by simp [h0])
theorem total_spec_call_error_proto_to_string_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_error_proto_to_string_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_error_proto_to_string_1") (xs:=[x0.val]) r592 (by simp [h0])
theorem total_spec_call_error_proto_to_string_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_error_proto_to_string_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_error_proto_to_string_2") (xs:=[x0.val, x1.val]) r593 (by simp [h0, h1])
theorem total_spec_call_error_proto_to_string_3_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_error_proto_to_string_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_error_proto_to_string_3") (xs:=[x0.val, x1.val]) r594 (by simp [h0, h1])
theorem total_spec_call_error_proto_to_string_4_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_error_proto_to_string_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_error_proto_to_string_4") (xs:=[x0.val, x1.val, x2.val]) r595 (by simp [h0, h1, h2])
theorem total_spec_call_error_proto_to_string_5_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_error_proto_to_string_5_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_error_proto_to_string_5") (xs:=[x0.val, x1.val, x2.val]) r596 (by simp [h0, h1, h2])
theorem total_spec_call_error_proto_to_string_6_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_error_proto_to_string_6_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_error_proto_to_string_6") (xs:=[x0.val, x1.val, x2.val]) r597 (by simp [h0, h1, h2])
theorem total_spec_call_global_eval_2 (x0 : E .t_bool) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_global_eval_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_global_eval") (xs:=[x0.val, x1.val]) r598 (by simp [h0, h1])
theorem total_spec_call_global_eval_1_2 (x0 : E .t_bool) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_global_eval_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_global_eval_1") (xs:=[x0.val, x1.val]) r599 (by simp [h0, h1])
theorem total_spec_call_global_eval_2_1 (x0 : E .t_prog) (h0 : x0.val.ok = true) : Safe (@F.spec_call_global_eval_2_1 x0) := by
  apply safe
  exact node (k:="spec_call_global_eval_2") (xs:=[x0.val]) r600 (by simp [h0])
theorem total_spec_call_global_eval_3_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_global_eval_3_1 x0) := by
  apply safe
  exact node (k:="spec_call_global_eval_3") (xs:=[x0.val]) r601 (by simp [h0])
theorem total_spec_call_global_is_finite_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_global_is_finite_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_global_is_finite_1") (xs:=[x0.val]) r602 (by simp [h0])
theorem total_spec_call_global_is_nan_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_global_is_nan_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_global_is_nan_1") (xs:=[x0.val]) r603 (by simp [h0])
theorem total_spec_call_object_call_1_2 (x0 : E .t_value) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_call_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_call_1") (xs:=[x0.val, x1.val]) r604 (by simp [h0, h1])
theorem total_spec_call_object_create_1_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_create_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_create_1") (xs:=[x0.val, x1.val]) r605 (by simp [h0, h1])
theorem total_spec_call_object_create_2_3 (x0 : E .t_out) (x1 : E .t_value) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_create_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_create_2") (xs:=[x0.val, x1.val, x2.val]) r606 (by simp [h0, h1, h2])
theorem total_spec_call_object_create_3_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_create_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_create_3") (xs:=[x0.val, x1.val]) r607 (by simp [h0, h1])
theorem total_spec_call_object_define_prop_1_3 (x0 : E .t_value) (x1 : E .t_value) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_define_prop_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_define_prop_1") (xs:=[x0.val, x1.val, x2.val]) r608 (by simp [h0, h1, h2])
theorem total_spec_call_object_define_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_define_prop_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_define_prop_2") (xs:=[x0.val, x1.val, x2.val]) r609 (by simp [h0, h1, h2])
theorem total_spec_call_object_define_prop_3_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_define_prop_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_define_prop_3") (xs:=[x0.val, x1.val, x2.val]) r610 (by simp [h0, h1, h2])
theorem total_spec_call_object_define_prop_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_define_prop_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_define_prop_4") (xs:=[x0.val, x1.val]) r611 (by simp [h0, h1])
theorem total_spec_call_object_define_props_1_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_define_props_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_define_props_1") (xs:=[x0.val, x1.val]) r612 (by simp [h0, h1])
theorem total_spec_call_object_define_props_2_2 (x0 : E .t_out) (x1 : E .t_object_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_define_props_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_define_props_2") (xs:=[x0.val, x1.val]) r613 (by simp [h0, h1])
theorem total_spec_call_object_define_props_3_4 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E (.seq .t_string)) (x3 : E (.seq (.pair .t_string .t_descriptor))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_object_define_props_3_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_object_define_props_3") (xs:=[x0.val, x1.val, x2.val, x3.val]) r614 (by simp [h0, h1, h2, h3])
theorem total_spec_call_object_define_props_4_6 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_object_loc) (x3 : E .t_string) (x4 : E (.seq .t_string)) (x5 : E (.seq (.pair .t_string .t_descriptor))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_call_object_define_props_4_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_call_object_define_props_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r615 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_call_object_define_props_5_6 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E (.seq .t_string)) (x4 : E (.seq (.pair .t_string .t_descriptor))) (x5 : E (.reply .t_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_call_object_define_props_5_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_call_object_define_props_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r616 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_call_object_define_props_6_2 (x0 : E .t_object_loc) (x1 : E (.seq (.pair .t_string .t_descriptor))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_define_props_6_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_define_props_6") (xs:=[x0.val, x1.val]) r617 (by simp [h0, h1])
theorem total_spec_call_object_define_props_7_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E (.seq (.pair .t_string .t_descriptor))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_define_props_7_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_define_props_7") (xs:=[x0.val, x1.val, x2.val]) r618 (by simp [h0, h1, h2])
theorem total_spec_call_object_freeze_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_freeze_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_freeze_1") (xs:=[x0.val]) r619 (by simp [h0])
theorem total_spec_call_object_freeze_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_freeze_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_freeze_2") (xs:=[x0.val, x1.val]) r620 (by simp [h0, h1])
theorem total_spec_call_object_freeze_3_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_object_freeze_3_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_object_freeze_3") (xs:=[x0.val, x1.val, x2.val, x3.val]) r621 (by simp [h0, h1, h2, h3])
theorem total_spec_call_object_freeze_4_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E .t_full_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_object_freeze_4_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_object_freeze_4") (xs:=[x0.val, x1.val, x2.val, x3.val]) r622 (by simp [h0, h1, h2, h3])
theorem total_spec_call_object_freeze_5_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_freeze_5_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_freeze_5") (xs:=[x0.val, x1.val, x2.val]) r623 (by simp [h0, h1, h2])
theorem total_spec_call_object_get_own_prop_descriptor_1_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_get_own_prop_descriptor_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_get_own_prop_descriptor_1") (xs:=[x0.val, x1.val]) r624 (by simp [h0, h1])
theorem total_spec_call_object_get_own_prop_descriptor_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_get_own_prop_descriptor_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_get_own_prop_descriptor_2") (xs:=[x0.val, x1.val]) r625 (by simp [h0, h1])
theorem total_spec_call_object_get_proto_of_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_get_proto_of_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_get_proto_of_1") (xs:=[x0.val]) r626 (by simp [h0])
theorem total_spec_call_object_is_extensible_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_is_extensible_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_is_extensible_1") (xs:=[x0.val]) r627 (by simp [h0])
theorem total_spec_call_object_is_frozen_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_is_frozen_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_is_frozen_1") (xs:=[x0.val]) r628 (by simp [h0])
theorem total_spec_call_object_is_frozen_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_is_frozen_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_is_frozen_2") (xs:=[x0.val, x1.val]) r629 (by simp [h0, h1])
theorem total_spec_call_object_is_frozen_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_is_frozen_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_is_frozen_3") (xs:=[x0.val, x1.val, x2.val]) r630 (by simp [h0, h1, h2])
theorem total_spec_call_object_is_frozen_4_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_full_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_is_frozen_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_is_frozen_4") (xs:=[x0.val, x1.val, x2.val]) r631 (by simp [h0, h1, h2])
theorem total_spec_call_object_is_frozen_5_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_full_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_is_frozen_5_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_is_frozen_5") (xs:=[x0.val, x1.val, x2.val]) r632 (by simp [h0, h1, h2])
theorem total_spec_call_object_is_sealed_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_is_sealed_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_is_sealed_1") (xs:=[x0.val]) r633 (by simp [h0])
theorem total_spec_call_object_is_sealed_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_is_sealed_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_is_sealed_2") (xs:=[x0.val, x1.val]) r634 (by simp [h0, h1])
theorem total_spec_call_object_is_sealed_3_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_is_sealed_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_is_sealed_3") (xs:=[x0.val, x1.val, x2.val]) r635 (by simp [h0, h1, h2])
theorem total_spec_call_object_new_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_new_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_new_1") (xs:=[x0.val]) r636 (by simp [h0])
theorem total_spec_call_object_prevent_extensions_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_prevent_extensions_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_prevent_extensions_1") (xs:=[x0.val]) r637 (by simp [h0])
theorem total_spec_call_object_proto_has_own_prop_1_2 (x0 : E .t_out) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_has_own_prop_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_has_own_prop_1") (xs:=[x0.val, x1.val]) r638 (by simp [h0, h1])
theorem total_spec_call_object_proto_has_own_prop_2_2 (x0 : E .t_out) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_has_own_prop_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_has_own_prop_2") (xs:=[x0.val, x1.val]) r639 (by simp [h0, h1])
theorem total_spec_call_object_proto_has_own_prop_3_1 (x0 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_proto_has_own_prop_3_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_proto_has_own_prop_3") (xs:=[x0.val]) r640 (by simp [h0])
theorem total_spec_call_object_proto_is_prototype_of_2_1_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_is_prototype_of_2_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_is_prototype_of_2_1") (xs:=[x0.val, x1.val]) r641 (by simp [h0, h1])
theorem total_spec_call_object_proto_is_prototype_of_2_2_2 (x0 : E .t_out) (x1 : E .t_object_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_is_prototype_of_2_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_is_prototype_of_2_2") (xs:=[x0.val, x1.val]) r642 (by simp [h0, h1])
theorem total_spec_call_object_proto_is_prototype_of_2_3_2 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_is_prototype_of_2_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_is_prototype_of_2_3") (xs:=[x0.val, x1.val]) r643 (by simp [h0, h1])
theorem total_spec_call_object_proto_is_prototype_of_2_4_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_is_prototype_of_2_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_is_prototype_of_2_4") (xs:=[x0.val, x1.val]) r644 (by simp [h0, h1])
theorem total_spec_call_object_proto_prop_is_enumerable_1_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_prop_is_enumerable_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_prop_is_enumerable_1") (xs:=[x0.val, x1.val]) r645 (by simp [h0, h1])
theorem total_spec_call_object_proto_prop_is_enumerable_2_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_prop_is_enumerable_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_prop_is_enumerable_2") (xs:=[x0.val, x1.val]) r646 (by simp [h0, h1])
theorem total_spec_call_object_proto_prop_is_enumerable_3_2 (x0 : E .t_out) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_proto_prop_is_enumerable_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_proto_prop_is_enumerable_3") (xs:=[x0.val, x1.val]) r647 (by simp [h0, h1])
theorem total_spec_call_object_proto_prop_is_enumerable_4_1 (x0 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_proto_prop_is_enumerable_4_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_proto_prop_is_enumerable_4") (xs:=[x0.val]) r648 (by simp [h0])
theorem total_spec_call_object_proto_to_string_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_proto_to_string_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_proto_to_string_1") (xs:=[x0.val]) r649 (by simp [h0])
theorem total_spec_call_object_proto_to_string_2_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_proto_to_string_2_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_proto_to_string_2") (xs:=[x0.val]) r650 (by simp [h0])
theorem total_spec_call_object_seal_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_call_object_seal_1_1 x0) := by
  apply safe
  exact node (k:="spec_call_object_seal_1") (xs:=[x0.val]) r651 (by simp [h0])
theorem total_spec_call_object_seal_2_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_call_object_seal_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_call_object_seal_2") (xs:=[x0.val, x1.val]) r652 (by simp [h0, h1])
theorem total_spec_call_object_seal_3_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.seq .t_string)) (x3 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_call_object_seal_3_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_call_object_seal_3") (xs:=[x0.val, x1.val, x2.val, x3.val]) r653 (by simp [h0, h1, h2, h3])
theorem total_spec_call_object_seal_4_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_object_seal_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_object_seal_4") (xs:=[x0.val, x1.val, x2.val]) r654 (by simp [h0, h1, h2])
theorem total_spec_call_prealloc_3 (x0 : E .t_prealloc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_call_prealloc_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_call_prealloc") (xs:=[x0.val, x1.val, x2.val]) r655 (by simp [h0, h1, h2])
theorem total_spec_call_string_non_empty_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_call_string_non_empty_1 x0) := by
  apply safe
  exact node (k:="spec_call_string_non_empty") (xs:=[x0.val]) r656 (by simp [h0])
theorem total_spec_check_object_coercible_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_check_object_coercible_1 x0) := by
  apply safe
  exact node (k:="spec_check_object_coercible") (xs:=[x0.val]) r657 (by simp [h0])
theorem total_spec_construct_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_construct_2 x0 x1) := by
  apply safe
  exact node (k:="spec_construct") (xs:=[x0.val, x1.val]) r658 (by simp [h0, h1])
theorem total_spec_construct_1_3 (x0 : E .t_construct) (x1 : E .t_object_loc) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_construct_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_construct_1") (xs:=[x0.val, x1.val, x2.val]) r659 (by simp [h0, h1, h2])
theorem total_spec_construct_1_after_bind_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_object_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_construct_1_after_bind_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_construct_1_after_bind") (xs:=[x0.val, x1.val, x2.val]) r660 (by simp [h0, h1, h2])
theorem total_spec_construct_bool_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_construct_bool_1_1 x0) := by
  apply safe
  exact node (k:="spec_construct_bool_1") (xs:=[x0.val]) r661 (by simp [h0])
theorem total_spec_construct_default_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_construct_default_2 x0 x1) := by
  apply safe
  exact node (k:="spec_construct_default") (xs:=[x0.val, x1.val]) r662 (by simp [h0, h1])
theorem total_spec_construct_default_1_3 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_construct_default_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_construct_default_1") (xs:=[x0.val, x1.val, x2.val]) r663 (by simp [h0, h1, h2])
theorem total_spec_construct_default_2_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_construct_default_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_construct_default_2") (xs:=[x0.val, x1.val]) r664 (by simp [h0, h1])
theorem total_spec_construct_number_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_construct_number_1_1 x0) := by
  apply safe
  exact node (k:="spec_construct_number_1") (xs:=[x0.val]) r665 (by simp [h0])
theorem total_spec_construct_prealloc_2 (x0 : E .t_prealloc) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_construct_prealloc_2 x0 x1) := by
  apply safe
  exact node (k:="spec_construct_prealloc") (xs:=[x0.val, x1.val]) r666 (by simp [h0, h1])
theorem total_spec_construct_string_1_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_construct_string_1_1 x0) := by
  apply safe
  exact node (k:="spec_construct_string_1") (xs:=[x0.val]) r667 (by simp [h0])
theorem total_spec_construct_string_2_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_construct_string_2_1 x0) := by
  apply safe
  exact node (k:="spec_construct_string_2") (xs:=[x0.val]) r668 (by simp [h0])
theorem total_spec_convert_twice_2 (x0 : E .t_ext_expr) (x1 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_convert_twice_2 x0 x1) := by
  apply safe
  exact node (k:="spec_convert_twice") (xs:=[x0.val, x1.val]) r669 (by simp [h0, h1])
theorem total_spec_convert_twice_1_2 (x0 : E .t_out) (x1 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_convert_twice_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_convert_twice_1") (xs:=[x0.val, x1.val]) r670 (by simp [h0, h1])
theorem total_spec_convert_twice_2_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_convert_twice_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_convert_twice_2") (xs:=[x0.val, x1.val]) r671 (by simp [h0, h1])
theorem total_spec_create_arguments_object_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_create_arguments_object_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_create_arguments_object") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r672 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_create_arguments_object_1_7 (x0 : E .t_object_loc) (x1 : E (.seq .t_string)) (x2 : E (.seq .t_value)) (x3 : E (.seq .t_env_loc)) (x4 : E .t_bool) (x5 : E .t_object_loc) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_create_arguments_object_1_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_create_arguments_object_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r673 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_create_arguments_object_2_4 (x0 : E .t_object_loc) (x1 : E .t_bool) (x2 : E .t_object_loc) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_create_arguments_object_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_create_arguments_object_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r674 (by simp [h0, h1, h2, h3])
theorem total_spec_create_arguments_object_3_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_attributes) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_create_arguments_object_3_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_create_arguments_object_3") (xs:=[x0.val, x1.val, x2.val, x3.val]) r675 (by simp [h0, h1, h2, h3])
theorem total_spec_create_arguments_object_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_create_arguments_object_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_create_arguments_object_4") (xs:=[x0.val, x1.val]) r676 (by simp [h0, h1])
theorem total_spec_create_new_function_in_3 (x0 : E .t_execution_ctx) (x1 : E (.seq .t_string)) (x2 : E .t_funcbody) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_create_new_function_in_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_create_new_function_in") (xs:=[x0.val, x1.val, x2.val]) r677 (by simp [h0, h1, h2])
theorem total_spec_creating_function_object_4 (x0 : E (.seq .t_string)) (x1 : E .t_funcbody) (x2 : E (.seq .t_env_loc)) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_creating_function_object_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_creating_function_object") (xs:=[x0.val, x1.val, x2.val, x3.val]) r678 (by simp [h0, h1, h2, h3])
theorem total_spec_creating_function_object_1_3 (x0 : E .t_bool) (x1 : E .t_object_loc) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_creating_function_object_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_creating_function_object_1") (xs:=[x0.val, x1.val, x2.val]) r679 (by simp [h0, h1, h2])
theorem total_spec_creating_function_object_2_3 (x0 : E .t_bool) (x1 : E .t_object_loc) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_creating_function_object_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_creating_function_object_2") (xs:=[x0.val, x1.val, x2.val]) r680 (by simp [h0, h1, h2])
theorem total_spec_creating_function_object_3_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_creating_function_object_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_creating_function_object_3") (xs:=[x0.val, x1.val]) r681 (by simp [h0, h1])
theorem total_spec_creating_function_object_4_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_creating_function_object_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_creating_function_object_4") (xs:=[x0.val, x1.val]) r682 (by simp [h0, h1])
theorem total_spec_creating_function_object_proto_1 (x0 : E .t_object_loc) (h0 : x0.val.ok = true) : Safe (@F.spec_creating_function_object_proto_1 x0) := by
  apply safe
  exact node (k:="spec_creating_function_object_proto") (xs:=[x0.val]) r683 (by simp [h0])
theorem total_spec_creating_function_object_proto_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_creating_function_object_proto_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_creating_function_object_proto_1") (xs:=[x0.val, x1.val]) r684 (by simp [h0, h1])
theorem total_spec_creating_function_object_proto_2_3 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_creating_function_object_proto_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_creating_function_object_proto_2") (xs:=[x0.val, x1.val, x2.val]) r685 (by simp [h0, h1, h2])
theorem total_spec_entering_eval_code_3 (x0 : E .t_bool) (x1 : E .t_funcbody) (x2 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_entering_eval_code_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_entering_eval_code") (xs:=[x0.val, x1.val, x2.val]) r686 (by simp [h0, h1, h2])
theorem total_spec_entering_eval_code_1_3 (x0 : E .t_funcbody) (x1 : E .t_ext_expr) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_entering_eval_code_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_entering_eval_code_1") (xs:=[x0.val, x1.val, x2.val]) r687 (by simp [h0, h1, h2])
theorem total_spec_entering_eval_code_2_2 (x0 : E .t_out) (x1 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_entering_eval_code_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_entering_eval_code_2") (xs:=[x0.val, x1.val]) r688 (by simp [h0, h1])
theorem total_spec_entering_func_code_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (x3 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_entering_func_code_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_entering_func_code") (xs:=[x0.val, x1.val, x2.val, x3.val]) r689 (by simp [h0, h1, h2, h3])
theorem total_spec_entering_func_code_1_6 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_funcbody) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_entering_func_code_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_entering_func_code_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r690 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_entering_func_code_2_5 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_funcbody) (x3 : E .t_out) (x4 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_entering_func_code_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_entering_func_code_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r691 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_entering_func_code_3_6 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (x2 : E .t_bool) (x3 : E .t_funcbody) (x4 : E .t_value) (x5 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_entering_func_code_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_entering_func_code_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r692 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_entering_func_code_4_2 (x0 : E .t_out) (x1 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_entering_func_code_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_entering_func_code_4") (xs:=[x0.val, x1.val]) r693 (by simp [h0, h1])
theorem total_spec_env_record_create_immutable_binding_2 (x0 : E .t_env_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_env_record_create_immutable_binding_2 x0 x1) := by
  apply safe
  exact node (k:="spec_env_record_create_immutable_binding") (xs:=[x0.val, x1.val]) r694 (by simp [h0, h1])
theorem total_spec_env_record_create_mutable_binding_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E (.opt .t_bool)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_env_record_create_mutable_binding_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_env_record_create_mutable_binding") (xs:=[x0.val, x1.val, x2.val]) r695 (by simp [h0, h1, h2])
theorem total_spec_env_record_create_mutable_binding_1_4 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_env_record_create_mutable_binding_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_env_record_create_mutable_binding_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r696 (by simp [h0, h1, h2, h3])
theorem total_spec_env_record_create_mutable_binding_2_5 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_object_loc) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_env_record_create_mutable_binding_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_env_record_create_mutable_binding_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r697 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_env_record_create_mutable_binding_3_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_env_record_create_mutable_binding_3_1 x0) := by
  apply safe
  exact node (k:="spec_env_record_create_mutable_binding_3") (xs:=[x0.val]) r698 (by simp [h0])
theorem total_spec_env_record_create_set_mutable_binding_5 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E (.opt .t_bool)) (x3 : E .t_value) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_env_record_create_set_mutable_binding_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_env_record_create_set_mutable_binding") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r699 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_env_record_create_set_mutable_binding_1_5 (x0 : E .t_out) (x1 : E .t_env_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_env_record_create_set_mutable_binding_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_env_record_create_set_mutable_binding_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r700 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_env_record_delete_binding_2 (x0 : E .t_env_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_env_record_delete_binding_2 x0 x1) := by
  apply safe
  exact node (k:="spec_env_record_delete_binding") (xs:=[x0.val, x1.val]) r701 (by simp [h0, h1])
theorem total_spec_env_record_delete_binding_1_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_env_record_delete_binding_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_env_record_delete_binding_1") (xs:=[x0.val, x1.val, x2.val]) r702 (by simp [h0, h1, h2])
theorem total_spec_env_record_get_binding_value_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_env_record_get_binding_value_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_env_record_get_binding_value") (xs:=[x0.val, x1.val, x2.val]) r703 (by simp [h0, h1, h2])
theorem total_spec_env_record_get_binding_value_1_4 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_env_record_get_binding_value_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_env_record_get_binding_value_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r704 (by simp [h0, h1, h2, h3])
theorem total_spec_env_record_get_binding_value_2_4 (x0 : E .t_string) (x1 : E .t_bool) (x2 : E .t_object_loc) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_env_record_get_binding_value_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_env_record_get_binding_value_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r705 (by simp [h0, h1, h2, h3])
theorem total_spec_env_record_has_binding_2 (x0 : E .t_env_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_env_record_has_binding_2 x0 x1) := by
  apply safe
  exact node (k:="spec_env_record_has_binding") (xs:=[x0.val, x1.val]) r706 (by simp [h0, h1])
theorem total_spec_env_record_has_binding_1_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_env_record_has_binding_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_env_record_has_binding_1") (xs:=[x0.val, x1.val, x2.val]) r707 (by simp [h0, h1, h2])
theorem total_spec_env_record_implicit_this_value_1 (x0 : E .t_env_loc) (h0 : x0.val.ok = true) : Safe (@F.spec_env_record_implicit_this_value_1 x0) := by
  apply safe
  exact node (k:="spec_env_record_implicit_this_value") (xs:=[x0.val]) r708 (by simp [h0])
theorem total_spec_env_record_implicit_this_value_1_2 (x0 : E .t_env_loc) (x1 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_env_record_implicit_this_value_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_env_record_implicit_this_value_1") (xs:=[x0.val, x1.val]) r709 (by simp [h0, h1])
theorem total_spec_env_record_initialize_immutable_binding_3 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_env_record_initialize_immutable_binding_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_env_record_initialize_immutable_binding") (xs:=[x0.val, x1.val, x2.val]) r710 (by simp [h0, h1, h2])
theorem total_spec_env_record_set_mutable_binding_4 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_env_record_set_mutable_binding_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_env_record_set_mutable_binding") (xs:=[x0.val, x1.val, x2.val, x3.val]) r711 (by simp [h0, h1, h2, h3])
theorem total_spec_env_record_set_mutable_binding_1_5 (x0 : E .t_env_loc) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (x4 : E .t_env_record) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_env_record_set_mutable_binding_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_env_record_set_mutable_binding_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r712 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_equal_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_equal_2 x0 x1) := by
  apply safe
  exact node (k:="spec_equal") (xs:=[x0.val, x1.val]) r713 (by simp [h0, h1])
theorem total_spec_equal_1_4 (x0 : E .t_type) (x1 : E .t_type) (x2 : E .t_value) (x3 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_equal_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_equal_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r714 (by simp [h0, h1, h2, h3])
theorem total_spec_equal_2_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.spec_equal_2_1 x0) := by
  apply safe
  exact node (k:="spec_equal_2") (xs:=[x0.val]) r715 (by simp [h0])
theorem total_spec_equal_3_3 (x0 : E .t_value) (x1 : E .t_conv) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_equal_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_equal_3") (xs:=[x0.val, x1.val, x2.val]) r716 (by simp [h0, h1, h2])
theorem total_spec_equal_4_2 (x0 : E .t_value) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_equal_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_equal_4") (xs:=[x0.val, x1.val]) r717 (by simp [h0, h1])
theorem total_spec_error_1 (x0 : E .t_native_error) (h0 : x0.val.ok = true) : Safe (@F.spec_error_1 x0) := by
  apply safe
  exact node (k:="spec_error") (xs:=[x0.val]) r718 (by simp [h0])
theorem total_spec_error_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_error_1_1 x0) := by
  apply safe
  exact node (k:="spec_error_1") (xs:=[x0.val]) r719 (by simp [h0])
theorem total_spec_error_or_cst_3 (x0 : E .t_bool) (x1 : E .t_native_error) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_error_or_cst_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_error_or_cst") (xs:=[x0.val, x1.val, x2.val]) r720 (by simp [h0, h1, h2])
theorem total_spec_error_or_void_2 (x0 : E .t_bool) (x1 : E .t_native_error) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_error_or_void_2 x0 x1) := by
  apply safe
  exact node (k:="spec_error_or_void") (xs:=[x0.val, x1.val]) r721 (by simp [h0, h1])
theorem total_spec_error_spec_1 {a : Ty} (x0 : E .t_native_error) (h0 : x0.val.ok = true) : Safe (@F.spec_error_spec_1 a x0) := by
  apply safe
  exact node (k:="spec_error_spec") (xs:=[x0.val]) r722 (by simp [h0])
theorem total_spec_error_spec_1_1 {a : Ty} (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_error_spec_1_1 a x0) := by
  apply safe
  exact node (k:="spec_error_spec_1") (xs:=[x0.val]) r723 (by simp [h0])
theorem total_spec_expr_get_value_1 (x0 : E .t_expr) (h0 : x0.val.ok = true) : Safe (@F.spec_expr_get_value_1 x0) := by
  apply safe
  exact node (k:="spec_expr_get_value") (xs:=[x0.val]) r724 (by simp [h0])
theorem total_spec_expr_get_value_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_expr_get_value_1_1 x0) := by
  apply safe
  exact node (k:="spec_expr_get_value_1") (xs:=[x0.val]) r725 (by simp [h0])
theorem total_spec_expr_get_value_conv_2 (x0 : E .t_conv) (x1 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_expr_get_value_conv_2 x0 x1) := by
  apply safe
  exact node (k:="spec_expr_get_value_conv") (xs:=[x0.val, x1.val]) r726 (by simp [h0, h1])
theorem total_spec_expr_get_value_conv_1_2 (x0 : E .t_conv) (x1 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_expr_get_value_conv_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_expr_get_value_conv_1") (xs:=[x0.val, x1.val]) r727 (by simp [h0, h1])
theorem total_spec_expr_get_value_conv_2_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_expr_get_value_conv_2_1 x0) := by
  apply safe
  exact node (k:="spec_expr_get_value_conv_2") (xs:=[x0.val]) r728 (by simp [h0])
theorem total_spec_from_descriptor_1 (x0 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) : Safe (@F.spec_from_descriptor_1 x0) := by
  apply safe
  exact node (k:="spec_from_descriptor") (xs:=[x0.val]) r729 (by simp [h0])
theorem total_spec_from_descriptor_1_2 (x0 : E .t_attributes) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_from_descriptor_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_from_descriptor_1") (xs:=[x0.val, x1.val]) r730 (by simp [h0, h1])
theorem total_spec_from_descriptor_2_3 (x0 : E .t_object_loc) (x1 : E .t_attributes_data) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_from_descriptor_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_from_descriptor_2") (xs:=[x0.val, x1.val, x2.val]) r731 (by simp [h0, h1, h2])
theorem total_spec_from_descriptor_3_3 (x0 : E .t_object_loc) (x1 : E .t_attributes_accessor) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_from_descriptor_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_from_descriptor_3") (xs:=[x0.val, x1.val, x2.val]) r732 (by simp [h0, h1, h2])
theorem total_spec_from_descriptor_4_3 (x0 : E .t_object_loc) (x1 : E .t_attributes) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_from_descriptor_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_from_descriptor_4") (xs:=[x0.val, x1.val, x2.val]) r733 (by simp [h0, h1, h2])
theorem total_spec_from_descriptor_5_3 (x0 : E .t_object_loc) (x1 : E .t_attributes) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_from_descriptor_5_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_from_descriptor_5") (xs:=[x0.val, x1.val, x2.val]) r734 (by simp [h0, h1, h2])
theorem total_spec_from_descriptor_6_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_from_descriptor_6_2 x0 x1) := by
  apply safe
  exact node (k:="spec_from_descriptor_6") (xs:=[x0.val, x1.val]) r735 (by simp [h0, h1])
theorem total_spec_function_get_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_get_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_function_get_1") (xs:=[x0.val, x1.val, x2.val]) r736 (by simp [h0, h1, h2])
theorem total_spec_function_has_instance_1_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_has_instance_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_has_instance_1") (xs:=[x0.val, x1.val]) r738 (by simp [h0, h1])
theorem total_spec_function_has_instance_2_2 (x0 : E .t_object_loc) (x1 : E .t_object_loc) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_has_instance_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_has_instance_2") (xs:=[x0.val, x1.val]) r739 (by simp [h0, h1])
theorem total_spec_function_has_instance_3_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_has_instance_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_has_instance_3") (xs:=[x0.val, x1.val]) r740 (by simp [h0, h1])
theorem total_spec_function_has_instance_after_bind_1_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_has_instance_after_bind_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_has_instance_after_bind_1") (xs:=[x0.val, x1.val]) r741 (by simp [h0, h1])
theorem total_spec_function_has_instance_after_bind_2_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_has_instance_after_bind_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_has_instance_after_bind_2") (xs:=[x0.val, x1.val]) r742 (by simp [h0, h1])
theorem total_spec_function_proto_apply_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_proto_apply_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_function_proto_apply") (xs:=[x0.val, x1.val, x2.val]) r743 (by simp [h0, h1, h2])
theorem total_spec_function_proto_apply_1_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_function_proto_apply_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_function_proto_apply_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r744 (by simp [h0, h1, h2, h3])
theorem total_spec_function_proto_apply_2_4 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_function_proto_apply_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_function_proto_apply_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r745 (by simp [h0, h1, h2, h3])
theorem total_spec_function_proto_apply_3_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.reply (.seq .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_proto_apply_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_function_proto_apply_3") (xs:=[x0.val, x1.val, x2.val]) r746 (by simp [h0, h1, h2])
theorem total_spec_function_proto_apply_get_args_3 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_proto_apply_get_args_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_function_proto_apply_get_args") (xs:=[x0.val, x1.val, x2.val]) r747 (by simp [h0, h1, h2])
theorem total_spec_function_proto_apply_get_args_1_4 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_function_proto_apply_get_args_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_function_proto_apply_get_args_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r748 (by simp [h0, h1, h2, h3])
theorem total_spec_function_proto_apply_get_args_2_4 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_function_proto_apply_get_args_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_function_proto_apply_get_args_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r749 (by simp [h0, h1, h2, h3])
theorem total_spec_function_proto_apply_get_args_3_2 (x0 : E .t_value) (x1 : E (.reply (.seq .t_value))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_apply_get_args_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_apply_get_args_3") (xs:=[x0.val, x1.val]) r750 (by simp [h0, h1])
theorem total_spec_function_proto_bind_1_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_proto_bind_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_function_proto_bind_1") (xs:=[x0.val, x1.val, x2.val]) r751 (by simp [h0, h1, h2])
theorem total_spec_function_proto_bind_2_3 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_function_proto_bind_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_function_proto_bind_2") (xs:=[x0.val, x1.val, x2.val]) r752 (by simp [h0, h1, h2])
theorem total_spec_function_proto_bind_3_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_3") (xs:=[x0.val, x1.val]) r753 (by simp [h0, h1])
theorem total_spec_function_proto_bind_4_2 (x0 : E .t_object_loc) (x1 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_4") (xs:=[x0.val, x1.val]) r754 (by simp [h0, h1])
theorem total_spec_function_proto_bind_5_1 (x0 : E .t_object_loc) (h0 : x0.val.ok = true) : Safe (@F.spec_function_proto_bind_5_1 x0) := by
  apply safe
  exact node (k:="spec_function_proto_bind_5") (xs:=[x0.val]) r755 (by simp [h0])
theorem total_spec_function_proto_bind_6_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_6_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_6") (xs:=[x0.val, x1.val]) r756 (by simp [h0, h1])
theorem total_spec_function_proto_bind_7_2 (x0 : E .t_object_loc) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_7_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_7") (xs:=[x0.val, x1.val]) r757 (by simp [h0, h1])
theorem total_spec_function_proto_bind_length_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_length_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_length") (xs:=[x0.val, x1.val]) r758 (by simp [h0, h1])
theorem total_spec_function_proto_bind_length_1_2 (x0 : E .t_object_loc) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_length_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_length_1") (xs:=[x0.val, x1.val]) r759 (by simp [h0, h1])
theorem total_spec_function_proto_bind_length_2_2 (x0 : E (.seq .t_value)) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_length_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_length_2") (xs:=[x0.val, x1.val]) r760 (by simp [h0, h1])
theorem total_spec_function_proto_bind_length_3_2 (x0 : E (.reply .t_int)) (x1 : E (.seq .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_function_proto_bind_length_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_function_proto_bind_length_3") (xs:=[x0.val, x1.val]) r761 (by simp [h0, h1])
theorem total_spec_get_value_1 (x0 : E .t_resvalue) (h0 : x0.val.ok = true) : Safe (@F.spec_get_value_1 x0) := by
  apply safe
  exact node (k:="spec_get_value") (xs:=[x0.val]) r762 (by simp [h0])
theorem total_spec_get_value_ref_b_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_get_value_ref_b_1_1 x0) := by
  apply safe
  exact node (k:="spec_get_value_ref_b_1") (xs:=[x0.val]) r763 (by simp [h0])
theorem total_spec_get_value_ref_c_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_get_value_ref_c_1_1 x0) := by
  apply safe
  exact node (k:="spec_get_value_ref_c_1") (xs:=[x0.val]) r764 (by simp [h0])
theorem total_spec_lexical_env_get_identifier_ref_3 (x0 : E (.seq .t_env_loc)) (x1 : E .t_string) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_lexical_env_get_identifier_ref_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_lexical_env_get_identifier_ref") (xs:=[x0.val, x1.val, x2.val]) r766 (by simp [h0, h1, h2])
theorem total_spec_lexical_env_get_identifier_ref_1_4 (x0 : E .t_env_loc) (x1 : E (.seq .t_env_loc)) (x2 : E .t_string) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_lexical_env_get_identifier_ref_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_lexical_env_get_identifier_ref_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r767 (by simp [h0, h1, h2, h3])
theorem total_spec_lexical_env_get_identifier_ref_2_5 (x0 : E .t_env_loc) (x1 : E (.seq .t_env_loc)) (x2 : E .t_string) (x3 : E .t_bool) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_lexical_env_get_identifier_ref_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_lexical_env_get_identifier_ref_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r768 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_list_expr_1 (x0 : E (.seq .t_expr)) (h0 : x0.val.ok = true) : Safe (@F.spec_list_expr_1 x0) := by
  apply safe
  exact node (k:="spec_list_expr") (xs:=[x0.val]) r769 (by simp [h0])
theorem total_spec_list_expr_1_2 (x0 : E (.seq .t_value)) (x1 : E (.seq .t_expr)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_list_expr_1_2 x0 x1) := by
  apply safe
  exact node (k:="spec_list_expr_1") (xs:=[x0.val, x1.val]) r770 (by simp [h0, h1])
theorem total_spec_list_expr_2_3 (x0 : E (.seq .t_value)) (x1 : E (.reply .t_value)) (x2 : E (.seq .t_expr)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_list_expr_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_list_expr_2") (xs:=[x0.val, x1.val, x2.val]) r771 (by simp [h0, h1, h2])
theorem total_spec_make_arg_getter_2 (x0 : E .t_string) (x1 : E (.seq .t_env_loc)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_make_arg_getter_2 x0 x1) := by
  apply safe
  exact node (k:="spec_make_arg_getter") (xs:=[x0.val, x1.val]) r772 (by simp [h0, h1])
theorem total_spec_make_arg_setter_2 (x0 : E .t_string) (x1 : E (.seq .t_env_loc)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_make_arg_setter_2 x0 x1) := by
  apply safe
  exact node (k:="spec_make_arg_setter") (xs:=[x0.val, x1.val]) r773 (by simp [h0, h1])
theorem total_spec_object_can_put_2 (x0 : E .t_object_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_can_put_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_can_put") (xs:=[x0.val, x1.val]) r774 (by simp [h0, h1])
theorem total_spec_object_can_put_1_3 (x0 : E .t_builtin_can_put) (x1 : E .t_object_loc) (x2 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_can_put_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_can_put_1") (xs:=[x0.val, x1.val, x2.val]) r775 (by simp [h0, h1, h2])
theorem total_spec_object_can_put_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_can_put_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_can_put_2") (xs:=[x0.val, x1.val, x2.val]) r776 (by simp [h0, h1, h2])
theorem total_spec_object_can_put_4_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_can_put_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_can_put_4") (xs:=[x0.val, x1.val, x2.val]) r777 (by simp [h0, h1, h2])
theorem total_spec_object_can_put_5_2 (x0 : E .t_object_loc) (x1 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_can_put_5_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_can_put_5") (xs:=[x0.val, x1.val]) r778 (by simp [h0, h1])
theorem total_spec_object_can_put_6_2 (x0 : E .t_attributes_data) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_can_put_6_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_can_put_6") (xs:=[x0.val, x1.val]) r779 (by simp [h0, h1])
theorem total_spec_object_default_value_2 (x0 : E .t_object_loc) (x1 : E (.opt .t_preftype)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_default_value_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_default_value") (xs:=[x0.val, x1.val]) r780 (by simp [h0, h1])
theorem total_spec_object_default_value_1_3 (x0 : E .t_builtin_default_value) (x1 : E .t_object_loc) (x2 : E (.opt .t_preftype)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_default_value_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_default_value_1") (xs:=[x0.val, x1.val, x2.val]) r781 (by simp [h0, h1, h2])
theorem total_spec_object_default_value_2_3 (x0 : E .t_object_loc) (x1 : E .t_preftype) (x2 : E .t_preftype) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_default_value_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_default_value_2") (xs:=[x0.val, x1.val, x2.val]) r782 (by simp [h0, h1, h2])
theorem total_spec_object_default_value_3_2 (x0 : E .t_object_loc) (x1 : E .t_preftype) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_default_value_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_default_value_3") (xs:=[x0.val, x1.val]) r783 (by simp [h0, h1])
theorem total_spec_object_default_value_4_0 : Safe (@F.spec_object_default_value_4_0) := by
  apply safe
  exact node (k:="spec_object_default_value_4") (xs:=[]) r784 (rfl)
theorem total_spec_object_default_value_sub_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_default_value_sub_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_default_value_sub_1") (xs:=[x0.val, x1.val, x2.val]) r785 (by simp [h0, h1, h2])
theorem total_spec_object_default_value_sub_2_3 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_default_value_sub_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_default_value_sub_2") (xs:=[x0.val, x1.val, x2.val]) r786 (by simp [h0, h1, h2])
theorem total_spec_object_default_value_sub_3_2 (x0 : E .t_out) (x1 : E .t_ext_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_default_value_sub_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_default_value_sub_3") (xs:=[x0.val, x1.val]) r787 (by simp [h0, h1])
theorem total_spec_object_define_own_prop_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_define_own_prop_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_define_own_prop") (xs:=[x0.val, x1.val, x2.val, x3.val]) r788 (by simp [h0, h1, h2, h3])
theorem total_spec_object_define_own_prop_1_5 (x0 : E .t_builtin_define_own_prop) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r789 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_2_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r790 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_3_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_full_descriptor) (x5 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r791 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_4_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_4_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r792 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_5_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_5_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r793 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_6a_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_6a_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_6a") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r794 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_6b_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_6b_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_6b") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r795 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_6c_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_6c_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_6c") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r796 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_array_2_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r797 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_array_2_1_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_2_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_2_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r798 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_3_5 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (x2 : E .t_bool) (x3 : E .t_descriptor) (x4 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r799 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_array_3c_7 (x0 : E .t_object_loc) (x1 : E .t_value) (x2 : E (.reply .t_int)) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3c_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3c") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r800 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_3d_e_7 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3d_e_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3d_e") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r801 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_3f_g_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3f_g_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3f_g") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r802 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_3h_i_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3h_i_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3h_i") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r803 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_3j_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (x6 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3j_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3j") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r804 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_3k_l_8 (x0 : E .t_object_loc) (x1 : E .t_out) (x2 : E .t_int) (x3 : E .t_int) (x4 : E .t_descriptor) (x5 : E .t_bool) (x6 : E .t_bool) (x7 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3k_l_8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3k_l") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val]) r805 (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
theorem total_spec_object_define_own_prop_array_3l_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r806 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_3l_ii_6 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_ii_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_ii") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r807 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_3l_ii_1_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_ii_1_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_ii_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r808 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_3l_ii_2_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_int) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_bool) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_ii_2_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_ii_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r809 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_3l_iii_1_5 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_iii_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_iii_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r810 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_define_own_prop_array_3l_iii_2_4 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (x2 : E .t_bool) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_iii_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_iii_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r811 (by simp [h0, h1, h2, h3])
theorem total_spec_object_define_own_prop_array_3l_iii_3_3 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_iii_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_iii_3") (xs:=[x0.val, x1.val, x2.val]) r812 (by simp [h0, h1, h2])
theorem total_spec_object_define_own_prop_array_3l_iii_4_3 (x0 : E .t_object_loc) (x1 : E .t_bool) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3l_iii_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3l_iii_4") (xs:=[x0.val, x1.val, x2.val]) r813 (by simp [h0, h1, h2])
theorem total_spec_object_define_own_prop_array_3m_n_2 (x0 : E .t_object_loc) (x1 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_3m_n_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_3m_n") (xs:=[x0.val, x1.val]) r814 (by simp [h0, h1])
theorem total_spec_object_define_own_prop_array_4a_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_4a_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_4a") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r815 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_4b_7 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_int)) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_4b_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_4b") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r816 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_4c_7 (x0 : E .t_object_loc) (x1 : E .t_int) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_int) (x5 : E .t_descriptor) (x6 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_4c_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_4c") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r817 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_5_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_5_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_5") (xs:=[x0.val, x1.val, x2.val, x3.val]) r818 (by simp [h0, h1, h2, h3])
theorem total_spec_object_define_own_prop_array_branch_3_4_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_branch_3_4_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_branch_3_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r819 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_branch_4_5_6 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_descriptor) (x3 : E .t_bool) (x4 : E .t_descriptor) (x5 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_branch_4_5_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_branch_4_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r820 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_define_own_prop_array_branch_4_5_a_7 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_int)) (x3 : E .t_descriptor) (x4 : E .t_bool) (x5 : E .t_descriptor) (x6 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_branch_4_5_a_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_branch_4_5_a") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r821 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_spec_object_define_own_prop_array_branch_4_5_b_8 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_int) (x3 : E .t_out) (x4 : E .t_descriptor) (x5 : E .t_bool) (x6 : E .t_descriptor) (x7 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) (h7 : x7.val.ok = true) : Safe (@F.spec_object_define_own_prop_array_branch_4_5_b_8 x0 x1 x2 x3 x4 x5 x6 x7) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_array_branch_4_5_b") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val, x7.val]) r822 (by simp [h0, h1, h2, h3, h4, h5, h6, h7])
theorem total_spec_object_define_own_prop_reject_1 (x0 : E .t_bool) (h0 : x0.val.ok = true) : Safe (@F.spec_object_define_own_prop_reject_1 x0) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_reject") (xs:=[x0.val]) r823 (by simp [h0])
theorem total_spec_object_define_own_prop_write_5 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_attributes) (x3 : E .t_descriptor) (x4 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_object_define_own_prop_write_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_object_define_own_prop_write") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r824 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_object_delete_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_delete_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_delete") (xs:=[x0.val, x1.val, x2.val]) r825 (by simp [h0, h1, h2])
theorem total_spec_object_delete_1_4 (x0 : E .t_builtin_delete) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_delete_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_delete_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r826 (by simp [h0, h1, h2, h3])
theorem total_spec_object_delete_2_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_bool) (x3 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_delete_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_delete_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r827 (by simp [h0, h1, h2, h3])
theorem total_spec_object_get_2 (x0 : E .t_object_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_get_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_get") (xs:=[x0.val, x1.val]) r828 (by simp [h0, h1])
theorem total_spec_object_get_1_4 (x0 : E .t_builtin_get) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_get_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_get_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r829 (by simp [h0, h1, h2, h3])
theorem total_spec_object_get_2_2 (x0 : E .t_value) (x1 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_get_2_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_get_2") (xs:=[x0.val, x1.val]) r830 (by simp [h0, h1])
theorem total_spec_object_get_3_2 (x0 : E .t_value) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_get_3_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_get_3") (xs:=[x0.val, x1.val]) r831 (by simp [h0, h1])
theorem total_spec_object_get_own_prop_2 (x0 : E .t_object_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_get_own_prop_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_get_own_prop") (xs:=[x0.val, x1.val]) r832 (by simp [h0, h1])
theorem total_spec_object_get_own_prop_1_3 (x0 : E .t_builtin_get_own_prop) (x1 : E .t_object_loc) (x2 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_get_own_prop_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_get_own_prop_1") (xs:=[x0.val, x1.val, x2.val]) r833 (by simp [h0, h1, h2])
theorem total_spec_object_get_own_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.opt .t_attributes)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_get_own_prop_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_get_own_prop_2") (xs:=[x0.val, x1.val, x2.val]) r834 (by simp [h0, h1, h2])
theorem total_spec_object_get_prop_2 (x0 : E .t_object_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_get_prop_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_get_prop") (xs:=[x0.val, x1.val]) r835 (by simp [h0, h1])
theorem total_spec_object_get_prop_1_3 (x0 : E .t_builtin_get_prop) (x1 : E .t_object_loc) (x2 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_get_prop_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_get_prop_1") (xs:=[x0.val, x1.val, x2.val]) r836 (by simp [h0, h1, h2])
theorem total_spec_object_get_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_get_prop_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_get_prop_2") (xs:=[x0.val, x1.val, x2.val]) r837 (by simp [h0, h1, h2])
theorem total_spec_object_get_prop_3_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_get_prop_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_get_prop_3") (xs:=[x0.val, x1.val, x2.val]) r838 (by simp [h0, h1, h2])
theorem total_spec_object_has_instance_2 (x0 : E .t_object_loc) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_has_instance_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_has_instance") (xs:=[x0.val, x1.val]) r839 (by simp [h0, h1])
theorem total_spec_object_has_instance_1_3 (x0 : E .t_builtin_has_instance) (x1 : E .t_object_loc) (x2 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_has_instance_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_has_instance_1") (xs:=[x0.val, x1.val, x2.val]) r840 (by simp [h0, h1, h2])
theorem total_spec_object_has_prop_2 (x0 : E .t_object_loc) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_object_has_prop_2 x0 x1) := by
  apply safe
  exact node (k:="spec_object_has_prop") (xs:=[x0.val, x1.val]) r841 (by simp [h0, h1])
theorem total_spec_object_has_prop_1_3 (x0 : E .t_builtin_has_prop) (x1 : E .t_object_loc) (x2 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_object_has_prop_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_object_has_prop_1") (xs:=[x0.val, x1.val, x2.val]) r842 (by simp [h0, h1, h2])
theorem total_spec_object_has_prop_2_1 (x0 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) : Safe (@F.spec_object_has_prop_2_1 x0) := by
  apply safe
  exact node (k:="spec_object_has_prop_2") (xs:=[x0.val]) r843 (by simp [h0])
theorem total_spec_object_put_4 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_object_put_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_object_put") (xs:=[x0.val, x1.val, x2.val, x3.val]) r844 (by simp [h0, h1, h2, h3])
theorem total_spec_object_put_1_6 (x0 : E .t_builtin_put) (x1 : E .t_value) (x2 : E .t_object_loc) (x3 : E .t_string) (x4 : E .t_value) (x5 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_put_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_put_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r845 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_put_2_6 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_put_2_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_put_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r846 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_put_3_6 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_put_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_put_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r847 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_put_4_6 (x0 : E .t_value) (x1 : E .t_object_loc) (x2 : E .t_string) (x3 : E .t_value) (x4 : E .t_bool) (x5 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.spec_object_put_4_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="spec_object_put_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r848 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_spec_object_put_5_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_object_put_5_1 x0) := by
  apply safe
  exact node (k:="spec_object_put_5") (xs:=[x0.val]) r849 (by simp [h0])
theorem total_spec_prim_new_object_1 (x0 : E .t_prim) (h0 : x0.val.ok = true) : Safe (@F.spec_prim_new_object_1 x0) := by
  apply safe
  exact node (k:="spec_prim_new_object") (xs:=[x0.val]) r850 (by simp [h0])
theorem total_spec_prim_value_get_2 (x0 : E .t_value) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_prim_value_get_2 x0 x1) := by
  apply safe
  exact node (k:="spec_prim_value_get") (xs:=[x0.val, x1.val]) r851 (by simp [h0, h1])
theorem total_spec_prim_value_get_1_3 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_prim_value_get_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_prim_value_get_1") (xs:=[x0.val, x1.val, x2.val]) r852 (by simp [h0, h1, h2])
theorem total_spec_prim_value_put_4 (x0 : E .t_value) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.spec_prim_value_put_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="spec_prim_value_put") (xs:=[x0.val, x1.val, x2.val, x3.val]) r853 (by simp [h0, h1, h2, h3])
theorem total_spec_prim_value_put_1_5 (x0 : E .t_prim) (x1 : E .t_string) (x2 : E .t_value) (x3 : E .t_bool) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.spec_prim_value_put_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="spec_prim_value_put_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r854 (by simp [h0, h1, h2, h3, h4])
theorem total_spec_put_value_2 (x0 : E .t_resvalue) (x1 : E .t_value) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_put_value_2 x0 x1) := by
  apply safe
  exact node (k:="spec_put_value") (xs:=[x0.val, x1.val]) r855 (by simp [h0, h1])
theorem total_spec_returns_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_returns_1 x0) := by
  apply safe
  exact node (k:="spec_returns") (xs:=[x0.val]) r856 (by simp [h0])
theorem total_spec_string_get_own_prop_1_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_full_descriptor)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_string_get_own_prop_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_string_get_own_prop_1") (xs:=[x0.val, x1.val, x2.val]) r857 (by simp [h0, h1, h2])
theorem total_spec_string_get_own_prop_2_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_string_get_own_prop_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_string_get_own_prop_2") (xs:=[x0.val, x1.val, x2.val]) r858 (by simp [h0, h1, h2])
theorem total_spec_string_get_own_prop_3_3 (x0 : E .t_object_loc) (x1 : E .t_string) (x2 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_string_get_own_prop_3_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_string_get_own_prop_3") (xs:=[x0.val, x1.val, x2.val]) r859 (by simp [h0, h1, h2])
theorem total_spec_string_get_own_prop_4_2 (x0 : E .t_string) (x1 : E .t_string) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_string_get_own_prop_4_2 x0 x1) := by
  apply safe
  exact node (k:="spec_string_get_own_prop_4") (xs:=[x0.val, x1.val]) r860 (by simp [h0, h1])
theorem total_spec_string_get_own_prop_5_2 (x0 : E .t_string) (x1 : E (.reply .t_int)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_string_get_own_prop_5_2 x0 x1) := by
  apply safe
  exact node (k:="spec_string_get_own_prop_5") (xs:=[x0.val, x1.val]) r861 (by simp [h0, h1])
theorem total_spec_string_get_own_prop_6_3 (x0 : E .t_string) (x1 : E .t_int) (x2 : E .t_int) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_string_get_own_prop_6_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_string_get_own_prop_6") (xs:=[x0.val, x1.val, x2.val]) r862 (by simp [h0, h1, h2])
theorem total_spec_to_boolean_0 : Safe (@F.spec_to_boolean_0) := by
  apply safe
  exact node (k:="spec_to_boolean") (xs:=[]) r863 (rfl)
theorem total_spec_to_boolean_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_boolean_1 x0) := by
  apply safe
  exact node (k:="spec_to_boolean") (xs:=[x0.val]) r864 (by simp [h0])
theorem total_spec_to_descriptor_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_descriptor_1 x0) := by
  apply safe
  exact node (k:="spec_to_descriptor") (xs:=[x0.val]) r865 (by simp [h0])
theorem total_spec_to_descriptor_1a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_1a_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_1a") (xs:=[x0.val, x1.val]) r866 (by simp [h0, h1])
theorem total_spec_to_descriptor_1b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_1b_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_1b") (xs:=[x0.val, x1.val, x2.val]) r867 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_1c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_1c_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_1c") (xs:=[x0.val, x1.val, x2.val]) r868 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_2a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_2a_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_2a") (xs:=[x0.val, x1.val]) r869 (by simp [h0, h1])
theorem total_spec_to_descriptor_2b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_2b_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_2b") (xs:=[x0.val, x1.val, x2.val]) r870 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_2c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_2c_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_2c") (xs:=[x0.val, x1.val, x2.val]) r871 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_3a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_3a_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_3a") (xs:=[x0.val, x1.val]) r872 (by simp [h0, h1])
theorem total_spec_to_descriptor_3b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_3b_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_3b") (xs:=[x0.val, x1.val, x2.val]) r873 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_3c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_3c_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_3c") (xs:=[x0.val, x1.val, x2.val]) r874 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_4a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_4a_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_4a") (xs:=[x0.val, x1.val]) r875 (by simp [h0, h1])
theorem total_spec_to_descriptor_4b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_4b_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_4b") (xs:=[x0.val, x1.val, x2.val]) r876 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_4c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_4c_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_4c") (xs:=[x0.val, x1.val, x2.val]) r877 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_5a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_5a_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_5a") (xs:=[x0.val, x1.val]) r878 (by simp [h0, h1])
theorem total_spec_to_descriptor_5b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_5b_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_5b") (xs:=[x0.val, x1.val, x2.val]) r879 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_5c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_5c_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_5c") (xs:=[x0.val, x1.val, x2.val]) r880 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_6a_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_6a_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_6a") (xs:=[x0.val, x1.val]) r881 (by simp [h0, h1])
theorem total_spec_to_descriptor_6b_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_6b_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_6b") (xs:=[x0.val, x1.val, x2.val]) r882 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_6c_3 (x0 : E .t_out) (x1 : E .t_object_loc) (x2 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.spec_to_descriptor_6c_3 x0 x1 x2) := by
  apply safe
  exact node (k:="spec_to_descriptor_6c") (xs:=[x0.val, x1.val, x2.val]) r883 (by simp [h0, h1, h2])
theorem total_spec_to_descriptor_7_2 (x0 : E .t_object_loc) (x1 : E .t_descriptor) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_descriptor_7_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_descriptor_7") (xs:=[x0.val, x1.val]) r884 (by simp [h0, h1])
theorem total_spec_to_int32_0 : Safe (@F.spec_to_int32_0) := by
  apply safe
  exact node (k:="spec_to_int32") (xs:=[]) r885 (rfl)
theorem total_spec_to_int32_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_int32_1 x0) := by
  apply safe
  exact node (k:="spec_to_int32") (xs:=[x0.val]) r886 (by simp [h0])
theorem total_spec_to_int32_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_to_int32_1_1 x0) := by
  apply safe
  exact node (k:="spec_to_int32_1") (xs:=[x0.val]) r887 (by simp [h0])
theorem total_spec_to_integer_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_integer_1 x0) := by
  apply safe
  exact node (k:="spec_to_integer") (xs:=[x0.val]) r888 (by simp [h0])
theorem total_spec_to_integer_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_to_integer_1_1 x0) := by
  apply safe
  exact node (k:="spec_to_integer_1") (xs:=[x0.val]) r889 (by simp [h0])
theorem total_spec_to_number_0 : Safe (@F.spec_to_number_0) := by
  apply safe
  exact node (k:="spec_to_number") (xs:=[]) r890 (rfl)
theorem total_spec_to_number_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_number_1 x0) := by
  apply safe
  exact node (k:="spec_to_number") (xs:=[x0.val]) r891 (by simp [h0])
theorem total_spec_to_number_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_to_number_1_1 x0) := by
  apply safe
  exact node (k:="spec_to_number_1") (xs:=[x0.val]) r892 (by simp [h0])
theorem total_spec_to_object_0 : Safe (@F.spec_to_object_0) := by
  apply safe
  exact node (k:="spec_to_object") (xs:=[]) r893 (rfl)
theorem total_spec_to_object_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_object_1 x0) := by
  apply safe
  exact node (k:="spec_to_object") (xs:=[x0.val]) r894 (by simp [h0])
theorem total_spec_to_primitive_2 (x0 : E .t_value) (x1 : E (.opt .t_preftype)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.spec_to_primitive_2 x0 x1) := by
  apply safe
  exact node (k:="spec_to_primitive") (xs:=[x0.val, x1.val]) r895 (by simp [h0, h1])
theorem total_spec_to_primitive_auto_0 : Safe (@F.spec_to_primitive_auto_0) := by
  apply safe
  exact node (k:="spec_to_primitive_auto") (xs:=[]) r896 (rfl)
theorem total_spec_to_string_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_string_1 x0) := by
  apply safe
  exact node (k:="spec_to_string") (xs:=[x0.val]) r898 (by simp [h0])
theorem total_spec_to_string_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_to_string_1_1 x0) := by
  apply safe
  exact node (k:="spec_to_string_1") (xs:=[x0.val]) r899 (by simp [h0])
theorem total_spec_to_uint32_0 : Safe (@F.spec_to_uint32_0) := by
  apply safe
  exact node (k:="spec_to_uint32") (xs:=[]) r900 (rfl)
theorem total_spec_to_uint32_1 (x0 : E .t_value) (h0 : x0.val.ok = true) : Safe (@F.spec_to_uint32_1 x0) := by
  apply safe
  exact node (k:="spec_to_uint32") (xs:=[x0.val]) r901 (by simp [h0])
theorem total_spec_to_uint32_1_1 (x0 : E .t_out) (h0 : x0.val.ok = true) : Safe (@F.spec_to_uint32_1_1 x0) := by
  apply safe
  exact node (k:="spec_to_uint32_1") (xs:=[x0.val]) r902 (by simp [h0])
theorem total_stat_block_1 (x0 : E (.seq .t_stat)) (h0 : x0.val.ok = true) : Safe (@F.stat_block_1 x0) := by
  apply safe
  exact node (k:="stat_block") (xs:=[x0.val]) r904 (by simp [h0])
theorem total_stat_block_1_2 (x0 : E .t_out) (x1 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_block_1_2 x0 x1) := by
  apply safe
  exact node (k:="stat_block_1") (xs:=[x0.val, x1.val]) r905 (by simp [h0, h1])
theorem total_stat_block_2_2 (x0 : E .t_resvalue) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_block_2_2 x0 x1) := by
  apply safe
  exact node (k:="stat_block_2") (xs:=[x0.val, x1.val]) r906 (by simp [h0, h1])
theorem total_stat_break_1 (x0 : E .t_label) (h0 : x0.val.ok = true) : Safe (@F.stat_break_1 x0) := by
  apply safe
  exact node (k:="stat_break") (xs:=[x0.val]) r907 (by simp [h0])
theorem total_stat_continue_1 (x0 : E .t_label) (h0 : x0.val.ok = true) : Safe (@F.stat_continue_1 x0) := by
  apply safe
  exact node (k:="stat_continue") (xs:=[x0.val]) r908 (by simp [h0])
theorem total_stat_debugger_0 : Safe (@F.stat_debugger_0) := by
  apply safe
  exact node (k:="stat_debugger") (xs:=[]) r909 (rfl)
theorem total_stat_do_while_3 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_do_while_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_do_while") (xs:=[x0.val, x1.val, x2.val]) r910 (by simp [h0, h1, h2])
theorem total_stat_do_while_1_4 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.stat_do_while_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="stat_do_while_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r911 (by simp [h0, h1, h2, h3])
theorem total_stat_do_while_2_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_do_while_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_do_while_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r912 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_do_while_3_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_do_while_3_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_do_while_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r913 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_do_while_4_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_do_while_4_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_do_while_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r914 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_do_while_5_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_do_while_5_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_do_while_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r915 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_do_while_6_4 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.stat_do_while_6_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="stat_do_while_6") (xs:=[x0.val, x1.val, x2.val, x3.val]) r916 (by simp [h0, h1, h2, h3])
theorem total_stat_do_while_7_5 (x0 : E (.seq .t_label)) (x1 : E .t_stat) (x2 : E .t_expr) (x3 : E .t_resvalue) (x4 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_do_while_7_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_do_while_7") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r917 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_expr_1 (x0 : E .t_expr) (h0 : x0.val.ok = true) : Safe (@F.stat_expr_1 x0) := by
  apply safe
  exact node (k:="stat_expr") (xs:=[x0.val]) r918 (by simp [h0])
theorem total_stat_expr_1_1 (x0 : E (.reply .t_value)) (h0 : x0.val.ok = true) : Safe (@F.stat_expr_1_1 x0) := by
  apply safe
  exact node (k:="stat_expr_1") (xs:=[x0.val]) r919 (by simp [h0])
theorem total_stat_for_5 (x0 : E (.seq .t_label)) (x1 : E (.opt .t_expr)) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r920 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_for_1_5 (x0 : E (.seq .t_label)) (x1 : E (.reply .t_value)) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r921 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_for_2_5 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r922 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_for_3_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E .t_expr) (x3 : E (.reply .t_value)) (x4 : E (.opt .t_expr)) (x5 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_for_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_for_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r923 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_for_4_5 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_4_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r924 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_for_5_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E .t_out) (x4 : E (.opt .t_expr)) (x5 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_for_5_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_for_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r925 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_for_6_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (x5 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_for_6_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_for_6") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r926 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_for_7_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (x5 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_for_7_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_for_7") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r927 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_for_8_5 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_8_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for_8") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r928 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_for_9_6 (x0 : E (.seq .t_label)) (x1 : E .t_resvalue) (x2 : E (.opt .t_expr)) (x3 : E .t_expr) (x4 : E (.reply .t_value)) (x5 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_for_9_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_for_9") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r929 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_for_var_5 (x0 : E (.seq .t_label)) (x1 : E (.seq (.pair .t_string (.opt .t_expr)))) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_var_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for_var") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r930 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_for_var_1_5 (x0 : E .t_out) (x1 : E (.seq .t_label)) (x2 : E (.opt .t_expr)) (x3 : E (.opt .t_expr)) (x4 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_for_var_1_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_for_var_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r931 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_if_3 (x0 : E .t_expr) (x1 : E .t_stat) (x2 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_if_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_if") (xs:=[x0.val, x1.val, x2.val]) r932 (by simp [h0, h1, h2])
theorem total_stat_if_1_3 (x0 : E (.reply .t_value)) (x1 : E .t_stat) (x2 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_if_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_if_1") (xs:=[x0.val, x1.val, x2.val]) r933 (by simp [h0, h1, h2])
theorem total_stat_label_2 (x0 : E .t_string) (x1 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_label_2 x0 x1) := by
  apply safe
  exact node (k:="stat_label") (xs:=[x0.val, x1.val]) r934 (by simp [h0, h1])
theorem total_stat_label_1_2 (x0 : E .t_label) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_label_1_2 x0 x1) := by
  apply safe
  exact node (k:="stat_label_1") (xs:=[x0.val, x1.val]) r935 (by simp [h0, h1])
theorem total_stat_return_1 (x0 : E (.opt .t_expr)) (h0 : x0.val.ok = true) : Safe (@F.stat_return_1 x0) := by
  apply safe
  exact node (k:="stat_return") (xs:=[x0.val]) r936 (by simp [h0])
theorem total_stat_return_1_1 (x0 : E (.reply .t_value)) (h0 : x0.val.ok = true) : Safe (@F.stat_return_1_1 x0) := by
  apply safe
  exact node (k:="stat_return_1") (xs:=[x0.val]) r937 (by simp [h0])
theorem total_stat_switch_3 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_switchbody) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_switch_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_switch") (xs:=[x0.val, x1.val, x2.val]) r938 (by simp [h0, h1, h2])
theorem total_stat_switch_1_3 (x0 : E (.reply .t_value)) (x1 : E (.seq .t_label)) (x2 : E .t_switchbody) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_switch_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_switch_1") (xs:=[x0.val, x1.val, x2.val]) r939 (by simp [h0, h1, h2])
theorem total_stat_switch_2_2 (x0 : E .t_out) (x1 : E (.seq .t_label)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_switch_2_2 x0 x1) := by
  apply safe
  exact node (k:="stat_switch_2") (xs:=[x0.val, x1.val]) r940 (by simp [h0, h1])
theorem total_stat_switch_default_5_4 (x0 : E .t_value) (x1 : E .t_resvalue) (x2 : E (.seq .t_stat)) (x3 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.stat_switch_default_5_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="stat_switch_default_5") (xs:=[x0.val, x1.val, x2.val, x3.val]) r941 (by simp [h0, h1, h2, h3])
theorem total_stat_switch_default_6_2 (x0 : E .t_out) (x1 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_switch_default_6_2 x0 x1) := by
  apply safe
  exact node (k:="stat_switch_default_6") (xs:=[x0.val, x1.val]) r942 (by simp [h0, h1])
theorem total_stat_switch_default_7_2 (x0 : E .t_resvalue) (x1 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_switch_default_7_2 x0 x1) := by
  apply safe
  exact node (k:="stat_switch_default_7") (xs:=[x0.val, x1.val]) r943 (by simp [h0, h1])
theorem total_stat_switch_default_8_3 (x0 : E .t_resvalue) (x1 : E .t_out) (x2 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_switch_default_8_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_switch_default_8") (xs:=[x0.val, x1.val, x2.val]) r944 (by simp [h0, h1, h2])
theorem total_stat_switch_default_A_1_6 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_switchclause)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_switch_default_A_1_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_switch_default_A_1") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r945 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_switch_default_A_2_7 (x0 : E (.reply .t_value)) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) (x5 : E (.seq .t_stat)) (x6 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.stat_switch_default_A_2_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="stat_switch_default_A_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r946 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_stat_switch_default_A_3_7 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) (x5 : E (.seq .t_stat)) (x6 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) (h6 : x6.val.ok = true) : Safe (@F.stat_switch_default_A_3_7 x0 x1 x2 x3 x4 x5 x6) := by
  apply safe
  exact node (k:="stat_switch_default_A_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val, x6.val]) r947 (by simp [h0, h1, h2, h3, h4, h5, h6])
theorem total_stat_switch_default_A_4_6 (x0 : E .t_resvalue) (x1 : E .t_value) (x2 : E (.seq .t_stat)) (x3 : E (.seq .t_switchclause)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_switch_default_A_4_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_switch_default_A_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r948 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_switch_default_A_5_6 (x0 : E .t_resvalue) (x1 : E .t_out) (x2 : E .t_value) (x3 : E (.seq .t_switchclause)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_switch_default_A_5_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_switch_default_A_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r949 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_switch_default_B_1_4 (x0 : E .t_value) (x1 : E .t_resvalue) (x2 : E (.seq .t_stat)) (x3 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.stat_switch_default_B_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="stat_switch_default_B_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r950 (by simp [h0, h1, h2, h3])
theorem total_stat_switch_default_B_2_6 (x0 : E (.reply .t_value)) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_switch_default_B_2_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_switch_default_B_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r951 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_switch_default_B_3_6 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_stat)) (x5 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) (h5 : x5.val.ok = true) : Safe (@F.stat_switch_default_B_3_6 x0 x1 x2 x3 x4 x5) := by
  apply safe
  exact node (k:="stat_switch_default_B_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val, x5.val]) r952 (by simp [h0, h1, h2, h3, h4, h5])
theorem total_stat_switch_default_B_4_3 (x0 : E .t_out) (x1 : E (.seq .t_stat)) (x2 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_switch_default_B_4_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_switch_default_B_4") (xs:=[x0.val, x1.val, x2.val]) r953 (by simp [h0, h1, h2])
theorem total_stat_switch_nodefault_1_3 (x0 : E .t_value) (x1 : E .t_resvalue) (x2 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_switch_nodefault_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_switch_nodefault_1") (xs:=[x0.val, x1.val, x2.val]) r954 (by simp [h0, h1, h2])
theorem total_stat_switch_nodefault_2_5 (x0 : E (.reply .t_value)) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_switch_nodefault_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_switch_nodefault_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r955 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_switch_nodefault_3_5 (x0 : E .t_bool) (x1 : E .t_value) (x2 : E .t_resvalue) (x3 : E (.seq .t_stat)) (x4 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_switch_nodefault_3_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_switch_nodefault_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r956 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_switch_nodefault_4_2 (x0 : E .t_out) (x1 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_switch_nodefault_4_2 x0 x1) := by
  apply safe
  exact node (k:="stat_switch_nodefault_4") (xs:=[x0.val, x1.val]) r957 (by simp [h0, h1])
theorem total_stat_switch_nodefault_5_2 (x0 : E .t_resvalue) (x1 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_switch_nodefault_5_2 x0 x1) := by
  apply safe
  exact node (k:="stat_switch_nodefault_5") (xs:=[x0.val, x1.val]) r958 (by simp [h0, h1])
theorem total_stat_switch_nodefault_6_3 (x0 : E .t_resvalue) (x1 : E .t_out) (x2 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_switch_nodefault_6_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_switch_nodefault_6") (xs:=[x0.val, x1.val, x2.val]) r959 (by simp [h0, h1, h2])
theorem total_stat_throw_1 (x0 : E .t_expr) (h0 : x0.val.ok = true) : Safe (@F.stat_throw_1 x0) := by
  apply safe
  exact node (k:="stat_throw") (xs:=[x0.val]) r960 (by simp [h0])
theorem total_stat_throw_1_1 (x0 : E (.reply .t_value)) (h0 : x0.val.ok = true) : Safe (@F.stat_throw_1_1 x0) := by
  apply safe
  exact node (k:="stat_throw_1") (xs:=[x0.val]) r961 (by simp [h0])
theorem total_stat_try_3 (x0 : E .t_stat) (x1 : E (.opt (.pair .t_string .t_stat))) (x2 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_try_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_try") (xs:=[x0.val, x1.val, x2.val]) r962 (by simp [h0, h1, h2])
theorem total_stat_try_1_3 (x0 : E .t_out) (x1 : E (.opt (.pair .t_string .t_stat))) (x2 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_try_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_try_1") (xs:=[x0.val, x1.val, x2.val]) r963 (by simp [h0, h1, h2])
theorem total_stat_try_2_4 (x0 : E .t_out) (x1 : E (.seq .t_env_loc)) (x2 : E .t_stat) (x3 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.stat_try_2_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="stat_try_2") (xs:=[x0.val, x1.val, x2.val, x3.val]) r964 (by simp [h0, h1, h2, h3])
theorem total_stat_try_3_2 (x0 : E .t_out) (x1 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_try_3_2 x0 x1) := by
  apply safe
  exact node (k:="stat_try_3") (xs:=[x0.val, x1.val]) r965 (by simp [h0, h1])
theorem total_stat_try_4_2 (x0 : E .t_res) (x1 : E (.opt .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_try_4_2 x0 x1) := by
  apply safe
  exact node (k:="stat_try_4") (xs:=[x0.val, x1.val]) r966 (by simp [h0, h1])
theorem total_stat_try_5_2 (x0 : E .t_res) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_try_5_2 x0 x1) := by
  apply safe
  exact node (k:="stat_try_5") (xs:=[x0.val, x1.val]) r967 (by simp [h0, h1])
theorem total_stat_var_decl_1 (x0 : E (.seq (.pair .t_string (.opt .t_expr)))) (h0 : x0.val.ok = true) : Safe (@F.stat_var_decl_1 x0) := by
  apply safe
  exact node (k:="stat_var_decl") (xs:=[x0.val]) r968 (by simp [h0])
theorem total_stat_var_decl_1_2 (x0 : E .t_out) (x1 : E (.seq (.pair .t_string (.opt .t_expr)))) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_var_decl_1_2 x0 x1) := by
  apply safe
  exact node (k:="stat_var_decl_1") (xs:=[x0.val, x1.val]) r969 (by simp [h0, h1])
theorem total_stat_var_decl_item_1 (x0 : E (.pair .t_string (.opt .t_expr))) (h0 : x0.val.ok = true) : Safe (@F.stat_var_decl_item_1 x0) := by
  apply safe
  exact node (k:="stat_var_decl_item") (xs:=[x0.val]) r970 (by simp [h0])
theorem total_stat_var_decl_item_1_3 (x0 : E .t_string) (x1 : E (.reply .t_ref)) (x2 : E .t_expr) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_var_decl_item_1_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_var_decl_item_1") (xs:=[x0.val, x1.val, x2.val]) r971 (by simp [h0, h1, h2])
theorem total_stat_var_decl_item_2_3 (x0 : E .t_string) (x1 : E .t_ref) (x2 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_var_decl_item_2_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_var_decl_item_2") (xs:=[x0.val, x1.val, x2.val]) r972 (by simp [h0, h1, h2])
theorem total_stat_var_decl_item_3_2 (x0 : E .t_string) (x1 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_var_decl_item_3_2 x0 x1) := by
  apply safe
  exact node (k:="stat_var_decl_item_3") (xs:=[x0.val, x1.val]) r973 (by simp [h0, h1])
theorem total_stat_while_3 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.stat_while_3 x0 x1 x2) := by
  apply safe
  exact node (k:="stat_while") (xs:=[x0.val, x1.val, x2.val]) r974 (by simp [h0, h1, h2])
theorem total_stat_while_1_4 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) : Safe (@F.stat_while_1_4 x0 x1 x2 x3) := by
  apply safe
  exact node (k:="stat_while_1") (xs:=[x0.val, x1.val, x2.val, x3.val]) r975 (by simp [h0, h1, h2, h3])
theorem total_stat_while_2_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_while_2_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_while_2") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r976 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_while_3_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_out) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_while_3_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_while_3") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r977 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_while_4_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_while_4_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_while_4") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r978 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_while_5_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_while_5_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_while_5") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r979 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_while_6_5 (x0 : E (.seq .t_label)) (x1 : E .t_expr) (x2 : E .t_stat) (x3 : E .t_resvalue) (x4 : E .t_res) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) (h3 : x3.val.ok = true) (h4 : x4.val.ok = true) : Safe (@F.stat_while_6_5 x0 x1 x2 x3 x4) := by
  apply safe
  exact node (k:="stat_while_6") (xs:=[x0.val, x1.val, x2.val, x3.val, x4.val]) r980 (by simp [h0, h1, h2, h3, h4])
theorem total_stat_with_2 (x0 : E .t_expr) (x1 : E .t_stat) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_with_2 x0 x1) := by
  apply safe
  exact node (k:="stat_with") (xs:=[x0.val, x1.val]) r981 (by simp [h0, h1])
theorem total_stat_with_1_2 (x0 : E .t_stat) (x1 : E (.reply .t_value)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.stat_with_1_2 x0 x1) := by
  apply safe
  exact node (k:="stat_with_1") (xs:=[x0.val, x1.val]) r982 (by simp [h0, h1])
theorem total_switchbody_nodefault_1 (x0 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) : Safe (@F.switchbody_nodefault_1 x0) := by
  apply safe
  exact node (k:="switchbody_nodefault") (xs:=[x0.val]) r990 (by simp [h0])
theorem total_switchbody_withdefault_3 (x0 : E (.seq .t_switchclause)) (x1 : E (.seq .t_stat)) (x2 : E (.seq .t_switchclause)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) (h2 : x2.val.ok = true) : Safe (@F.switchbody_withdefault_3 x0 x1 x2) := by
  apply safe
  exact node (k:="switchbody_withdefault") (xs:=[x0.val, x1.val, x2.val]) r991 (by simp [h0, h1, h2])
theorem total_switchclause_intro_2 (x0 : E .t_expr) (x1 : E (.seq .t_stat)) (h0 : x0.val.ok = true) (h1 : x1.val.ok = true) : Safe (@F.switchclause_intro_2 x0 x1) := by
  apply safe
  exact node (k:="switchclause_intro") (xs:=[x0.val, x1.val]) r992 (by simp [h0, h1])
theorem total_type_bool_0 : Safe (@F.type_bool_0) := by
  apply safe
  exact node (k:="type_bool") (xs:=[]) r997 (rfl)
theorem total_type_null_0 : Safe (@F.type_null_0) := by
  apply safe
  exact node (k:="type_null") (xs:=[]) r998 (rfl)
theorem total_type_number_0 : Safe (@F.type_number_0) := by
  apply safe
  exact node (k:="type_number") (xs:=[]) r999 (rfl)
theorem total_type_object_0 : Safe (@F.type_object_0) := by
  apply safe
  exact node (k:="type_object") (xs:=[]) r1000 (rfl)
theorem total_type_string_0 : Safe (@F.type_string_0) := by
  apply safe
  exact node (k:="type_string") (xs:=[]) r1002 (rfl)
theorem total_type_undef_0 : Safe (@F.type_undef_0) := by
  apply safe
  exact node (k:="type_undef") (xs:=[]) r1003 (rfl)
theorem total_unary_op_add_0 : Safe (@F.unary_op_add_0) := by
  apply safe
  exact node (k:="unary_op_add") (xs:=[]) r1005 (rfl)
theorem total_unary_op_bitwise_not_0 : Safe (@F.unary_op_bitwise_not_0) := by
  apply safe
  exact node (k:="unary_op_bitwise_not") (xs:=[]) r1006 (rfl)
theorem total_unary_op_delete_0 : Safe (@F.unary_op_delete_0) := by
  apply safe
  exact node (k:="unary_op_delete") (xs:=[]) r1007 (rfl)
theorem total_unary_op_neg_0 : Safe (@F.unary_op_neg_0) := by
  apply safe
  exact node (k:="unary_op_neg") (xs:=[]) r1008 (rfl)
theorem total_unary_op_not_0 : Safe (@F.unary_op_not_0) := by
  apply safe
  exact node (k:="unary_op_not") (xs:=[]) r1009 (rfl)
theorem total_unary_op_typeof_0 : Safe (@F.unary_op_typeof_0) := by
  apply safe
  exact node (k:="unary_op_typeof") (xs:=[]) r1010 (rfl)
theorem total_unary_op_void_0 : Safe (@F.unary_op_void_0) := by
  apply safe
  exact node (k:="unary_op_void") (xs:=[]) r1011 (rfl)
end JsProof.JSCert.Typed.Total
