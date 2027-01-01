import JSiteSymbolReject

/-!
Inversion through all alternative heads of the two implicated families.
No hypothesis about the final output or the remaining children is needed.
-/
namespace JsProof.JSCert.Typed.Inspection
open Concrete Total Routing
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem referenceConvert {cfg : Input} {g xs} (r : Family11 cfg g xs)
    (hit : Convert (payload g))
    (ok : defined g = true) : False := by
  cases r with
  | red_expr_assign_1_compound => exact noConvert (k:="expr_assign_1") (xs:=[_,_,_]) r216 (by decide) hit
  | red_expr_assign_2_compound_get_value => exact noConvert (k:="expr_assign_2") (xs:=[_,_,_,_]) r217 (by decide) hit
  | red_expr_assign_3_compound_op => exact noConvert (k:="expr_assign_3") (xs:=[_,_,_,_]) r218 (by decide) hit
  | red_expr_assign_3' => exact noConvert (k:="expr_assign_3'") (xs:=[_,_]) r219 (by decide) hit
  | red_expr_assign_4_put_value => exact noConvert (k:="expr_assign_4") (xs:=[_,_]) r220 (by decide) hit
  | red_expr_assign_5_return => exact noConvert (k:="expr_assign_5") (xs:=[_,_]) r221 (by decide) hit
  | red_expr_binary_op_coma => exact noConvert (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_spec_returns => exact noConvert (k:="spec_returns") (xs:=[_]) r856 (by decide) hit
  | red_spec_prim_new_object_bool => exact noConvert (k:="spec_prim_new_object") (xs:=[_]) r850 (by decide) hit
  | red_spec_prim_new_object_number => exact noConvert (k:="spec_prim_new_object") (xs:=[_]) r850 (by decide) hit
  | red_spec_prim_new_object_string => exact noConvert (k:="spec_prim_new_object") (xs:=[_]) r850 (by decide) hit
  | red_spec_to_primitive_pref_prim => exact noConvert (k:="spec_to_primitive") (xs:=[_,_]) r895 (by decide) hit
  | red_spec_to_primitive_pref_object => exact noConvert (k:="spec_to_primitive") (xs:=[_,_]) r895 (by decide) hit
  | red_spec_to_boolean _ _ _ _ bind => exact noDefined hit bind ok
  | red_spec_to_number_prim => exact noConvert (k:="spec_to_number") (xs:=[_]) r891 (by decide) hit
  | red_spec_to_number_object => exact noConvert (k:="spec_to_number") (xs:=[_]) r891 (by decide) hit
  | red_spec_to_number_1 => exact noConvert (k:="spec_to_number_1") (xs:=[_]) r892 (by decide) hit
  | red_spec_to_integer => exact noConvert (k:="spec_to_integer") (xs:=[_]) r888 (by decide) hit
  | red_spec_to_integer_1 => exact noConvert (k:="spec_to_integer_1") (xs:=[_]) r889 (by decide) hit
  | red_spec_to_string_prim => exact noConvert (k:="spec_to_string") (xs:=[_]) r898 (by decide) hit
  | red_spec_to_string_object => exact noConvert (k:="spec_to_string") (xs:=[_]) r898 (by decide) hit
  | red_spec_to_string_1 => exact noConvert (k:="spec_to_string_1") (xs:=[_]) r899 (by decide) hit
  | red_spec_to_object_undef_or_null => exact noConvert (k:="spec_to_object") (xs:=[_]) r894 (by decide) hit
  | red_spec_to_object_prim => exact noConvert (k:="spec_to_object") (xs:=[_]) r894 (by decide) hit

theorem referenceLazy {cfg : Input} {g xs} (r : Family10 cfg g xs)
    (hit : Lazy (payload g))
    (all : ∀ x ∈ xs, CleanTree (Applies cfg) x) : False := by
  cases r with
  | red_expr_binary_op_equal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_binary_op_disequal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_binary_op_disequal_1 => exact noLazy (k:="expr_binary_op_disequal_1") (xs:=[_]) r228 (by decide) hit
  | red_spec_equal => exact noLazy (k:="spec_equal") (xs:=[_,_]) r713 (by decide) hit
  | red_spec_equal_1_same_type => exact noLazy (k:="spec_equal_1") (xs:=[_,_,_,_]) r714 (by decide) hit
  | red_spec_equal_1_diff_type => exact noLazy (k:="spec_equal_1") (xs:=[_,_,_,_]) r714 (by decide) hit
  | red_spec_equal_2_return => exact noLazy (k:="spec_equal_2") (xs:=[_]) r715 (by decide) hit
  | red_spec_equal_3_convert_and_recurse => exact noLazy (k:="spec_equal_3") (xs:=[_,_,_]) r716 (by decide) hit
  | red_spec_equal_4_recurse => exact noLazy (k:="spec_equal_4") (xs:=[_,_]) r717 (by decide) hit
  | red_expr_binary_op_strict_equal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_binary_op_strict_disequal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_bitwise_op => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_bitwise_op_1 => exact noLazy (k:="expr_bitwise_op_1") (xs:=[_,_,_]) r230 (by decide) hit
  | red_expr_bitwise_op_2 => exact noLazy (k:="expr_bitwise_op_2") (xs:=[_,_,_]) r231 (by decide) hit
  | red_expr_binary_op_lazy => exact noLazy (k:="expr_binary_op") (xs:=[_,_,_]) r222 (by decide) hit
  | red_expr_lazy_op_1 v0 v1 v2 v3 v4 v5 v6 v7 =>
    have requested : Convert (F.spec_to_boolean_1 v5).val :=
      forced (a:=v3) (s:=v1) (b:=v4) (v:=v5) hit
    have child := all _ (.head _)
    obtain ⟨name,plain,onlyOne⟩ := convertCase requested
    cases child with
    | infer ready step _ =>
      exact referenceConvert (reference_only step name plain onlyOne) requested ready
  | red_expr_lazy_op_2_first => exact noLazy (k:="expr_lazy_op_2") (xs:=[_,_,_,_]) r254 (by decide) hit
  | red_expr_lazy_op_2_second => exact noLazy (k:="expr_lazy_op_2") (xs:=[_,_,_,_]) r254 (by decide) hit
  | red_expr_lazy_op_2_second_1 => exact noLazy (k:="expr_lazy_op_2_1") (xs:=[_]) r255 (by decide) hit
  | red_expr_conditional => exact noLazy (k:="expr_conditional") (xs:=[_,_,_]) r238 (by decide) hit
  | red_expr_conditional_1 => exact noLazy (k:="expr_conditional_1") (xs:=[_,_,_]) r239 (by decide) hit
  | red_expr_conditional_2 => exact noLazy (k:="expr_conditional_2") (xs:=[_]) r240 (by decide) hit
  | red_expr_assign => exact noLazy (k:="expr_assign") (xs:=[_,_,_]) r215 (by decide) hit
  | red_expr_assign_1_simple => exact noLazy (k:="expr_assign_1") (xs:=[_,_,_]) r216 (by decide) hit

theorem executionConvert {cfg : Input} {g xs} (r : Execution.Family11 cfg g xs)
    (hit : Convert (payload g))
    (ok : defined g = true) : False := by
  cases r with
  | red_expr_assign_1_compound => exact noConvert (k:="expr_assign_1") (xs:=[_,_,_]) r216 (by decide) hit
  | red_expr_assign_2_compound_get_value => exact noConvert (k:="expr_assign_2") (xs:=[_,_,_,_]) r217 (by decide) hit
  | red_expr_assign_3_compound_op => exact noConvert (k:="expr_assign_3") (xs:=[_,_,_,_]) r218 (by decide) hit
  | red_expr_assign_3' => exact noConvert (k:="expr_assign_3'") (xs:=[_,_]) r219 (by decide) hit
  | red_expr_assign_4_put_value => exact noConvert (k:="expr_assign_4") (xs:=[_,_]) r220 (by decide) hit
  | red_expr_assign_5_return => exact noConvert (k:="expr_assign_5") (xs:=[_,_]) r221 (by decide) hit
  | red_expr_binary_op_coma => exact noConvert (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_spec_returns => exact noConvert (k:="spec_returns") (xs:=[_]) r856 (by decide) hit
  | red_spec_prim_new_object_bool => exact noConvert (k:="spec_prim_new_object") (xs:=[_]) r850 (by decide) hit
  | red_spec_prim_new_object_number => exact noConvert (k:="spec_prim_new_object") (xs:=[_]) r850 (by decide) hit
  | red_spec_prim_new_object_string => exact noConvert (k:="spec_prim_new_object") (xs:=[_]) r850 (by decide) hit
  | red_spec_to_primitive_pref_prim => exact noConvert (k:="spec_to_primitive") (xs:=[_,_]) r895 (by decide) hit
  | red_spec_to_primitive_pref_object => exact noConvert (k:="spec_to_primitive") (xs:=[_,_]) r895 (by decide) hit
  | red_spec_to_boolean _ _ _ _ bind => exact noDefined hit bind ok
  | red_spec_to_number_prim => exact noConvert (k:="spec_to_number") (xs:=[_]) r891 (by decide) hit
  | red_spec_to_number_object => exact noConvert (k:="spec_to_number") (xs:=[_]) r891 (by decide) hit
  | red_spec_to_number_1 => exact noConvert (k:="spec_to_number_1") (xs:=[_]) r892 (by decide) hit
  | red_spec_to_integer => exact noConvert (k:="spec_to_integer") (xs:=[_]) r888 (by decide) hit
  | red_spec_to_integer_1 => exact noConvert (k:="spec_to_integer_1") (xs:=[_]) r889 (by decide) hit
  | red_spec_to_string_prim => exact noConvert (k:="spec_to_string") (xs:=[_]) r898 (by decide) hit
  | red_spec_to_string_object => exact noConvert (k:="spec_to_string") (xs:=[_]) r898 (by decide) hit
  | red_spec_to_string_1 => exact noConvert (k:="spec_to_string_1") (xs:=[_]) r899 (by decide) hit
  | red_spec_to_object_undef_or_null => exact noConvert (k:="spec_to_object") (xs:=[_]) r894 (by decide) hit
  | red_spec_to_object_prim => exact noConvert (k:="spec_to_object") (xs:=[_]) r894 (by decide) hit

theorem executionLazy {cfg : Input} {g xs} (r : Execution.Family10 cfg g xs)
    (hit : Lazy (payload g))
    (all : ∀ x ∈ xs, CleanTree (Execution.Applies cfg) x) : False := by
  cases r with
  | red_expr_binary_op_equal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_binary_op_disequal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_binary_op_disequal_1 => exact noLazy (k:="expr_binary_op_disequal_1") (xs:=[_]) r228 (by decide) hit
  | red_spec_equal => exact noLazy (k:="spec_equal") (xs:=[_,_]) r713 (by decide) hit
  | red_spec_equal_1_same_type => exact noLazy (k:="spec_equal_1") (xs:=[_,_,_,_]) r714 (by decide) hit
  | red_spec_equal_1_diff_type => exact noLazy (k:="spec_equal_1") (xs:=[_,_,_,_]) r714 (by decide) hit
  | red_spec_equal_2_return => exact noLazy (k:="spec_equal_2") (xs:=[_]) r715 (by decide) hit
  | red_spec_equal_3_convert_and_recurse => exact noLazy (k:="spec_equal_3") (xs:=[_,_,_]) r716 (by decide) hit
  | red_spec_equal_4_recurse => exact noLazy (k:="spec_equal_4") (xs:=[_,_]) r717 (by decide) hit
  | red_expr_binary_op_strict_equal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_binary_op_strict_disequal => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_bitwise_op => exact noLazy (k:="expr_binary_op_3") (xs:=[_,_,_]) r225 (by decide) hit
  | red_expr_bitwise_op_1 => exact noLazy (k:="expr_bitwise_op_1") (xs:=[_,_,_]) r230 (by decide) hit
  | red_expr_bitwise_op_2 => exact noLazy (k:="expr_bitwise_op_2") (xs:=[_,_,_]) r231 (by decide) hit
  | red_expr_binary_op_lazy => exact noLazy (k:="expr_binary_op") (xs:=[_,_,_]) r222 (by decide) hit
  | red_expr_lazy_op_1 v0 v1 v2 v3 v4 v5 v6 v7 =>
    have requested : Convert (F.spec_to_boolean_1 v5).val :=
      forced (a:=v3) (s:=v1) (b:=v4) (v:=v5) hit
    have child := all _ (.head _)
    obtain ⟨name,plain,onlyOne⟩ := convertCase requested
    cases child with
    | infer ready step _ =>
      exact executionConvert (execution_only step name plain onlyOne) requested ready
  | red_expr_lazy_op_2_first => exact noLazy (k:="expr_lazy_op_2") (xs:=[_,_,_,_]) r254 (by decide) hit
  | red_expr_lazy_op_2_second => exact noLazy (k:="expr_lazy_op_2") (xs:=[_,_,_,_]) r254 (by decide) hit
  | red_expr_lazy_op_2_second_1 => exact noLazy (k:="expr_lazy_op_2_1") (xs:=[_]) r255 (by decide) hit
  | red_expr_conditional => exact noLazy (k:="expr_conditional") (xs:=[_,_,_]) r238 (by decide) hit
  | red_expr_conditional_1 => exact noLazy (k:="expr_conditional_1") (xs:=[_,_,_]) r239 (by decide) hit
  | red_expr_conditional_2 => exact noLazy (k:="expr_conditional_2") (xs:=[_]) r240 (by decide) hit
  | red_expr_assign => exact noLazy (k:="expr_assign") (xs:=[_,_,_]) r215 (by decide) hit
  | red_expr_assign_1_simple => exact noLazy (k:="expr_assign_1") (xs:=[_,_,_]) r216 (by decide) hit

theorem alwaysBlocked {cfg : Input} {g : Judgment} (h : Lazy (payload g)) :
    ¬ Checked cfg g ∧ ¬ Certified cfg g := by
  obtain ⟨name,plain,one⟩ := lazyCase h
  constructor
  · intro d
    cases (checked cfg g).mp d with
    | infer _ act all => exact referenceLazy (reference_only act name plain one) h all
  · intro d
    cases d with
    | infer _ act all => exact executionLazy (execution_only act name plain one) h all

end JsProof.JSCert.Typed.Inspection
