import JSiteFaultBoundary
import JSiteParser

namespace JsProof.JSCert.Typed.Total.Site
open Concrete
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem repair_get_descriptor (v6 : E .t_value) (extra1 : (∃ i, v6.val = Concrete.loc i)) : Safe (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.Some_1 .t_value v6) (@F.None_0 .t_value) (@F.Some_1 .t_bool (@F.true_0)) (@F.Some_1 .t_bool (@F.true_0))) := by
  obtain ⟨i,h⟩ := extra1
  exact FaultCollision.genuine h true

theorem repair_get_child (v0 : E .t_state) (v3 : E .t_descriptor) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E (.seq (.pair .t_propname .t_propbody))) (i3 : (@F.expr_object_3_get_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true) (extra1 : (∃ i, v6.val = Concrete.loc i)) (g1 : (v3 = (F.descriptor_intro_6 (F.None_0) (F.None_0) (F.Some_1 v6) (F.None_0) (F.Some_1 (F.true_0)) (F.Some_1 (F.true_0))))) : Safe (@F.expr_object_4_4 v4 v5 v3 v7) := by
  have parts := inputs "expr_object_3_get" [v4.val,v5.val,(F.out_ter_2 v0 v6).val,v7.val] i3
  have desc := transfer g1 (repair_get_descriptor v6 extra1).2
  exact total_expr_object_4_4 v4 v5 v3 v7 (first parts) (first (rest parts)) desc
    (first (rest (rest (rest parts))))

theorem repair_set_descriptor (v6 : E .t_value) (extra1 : (∃ i, v6.val = Concrete.loc i)) : Safe (@F.descriptor_intro_6 (@F.None_0 .t_value) (@F.None_0 .t_bool) (@F.None_0 .t_value) (@F.Some_1 .t_value v6) (@F.Some_1 .t_bool (@F.true_0)) (@F.Some_1 .t_bool (@F.true_0))) := by
  obtain ⟨i,h⟩ := extra1
  exact FaultCollision.genuine h false

theorem repair_set_child (v0 : E .t_state) (v3 : E .t_descriptor) (v4 : E .t_object_loc) (v5 : E .t_string) (v6 : E .t_value) (v7 : E (.seq (.pair .t_propname .t_propbody))) (i3 : (@F.expr_object_3_set_4 v4 v5 (@F.out_ter_2 v0 (@F.res_normal_1 (@F.resvalue_value_1 v6))) v7).val.ok = true) (extra1 : (∃ i, v6.val = Concrete.loc i)) (g1 : (v3 = (F.descriptor_intro_6 (F.None_0) (F.None_0) (F.None_0) (F.Some_1 v6) (F.Some_1 (F.true_0)) (F.Some_1 (F.true_0))))) : Safe (@F.expr_object_4_4 v4 v5 v3 v7) := by
  have parts := inputs "expr_object_3_set" [v4.val,v5.val,(F.out_ter_2 v0 v6).val,v7.val] i3
  have desc := transfer g1 (repair_set_descriptor v6 extra1).2
  exact total_expr_object_4_4 v4 v5 v3 v7 (first parts) (first (rest parts)) desc
    (first (rest (rest (rest parts))))

theorem repair_join_undef (cfg : Input) (v0 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v6 : E .t_out) (v7 : E .t_value) (i1 : v0.val.ok = true) (i2 : v2.val.ok = true) (i3 : (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val.ok = true) (d2 : Previous cfg (.expr v0 v2 (F.spec_to_string_1 (F.lit2)) v6)) : Safe (@F.spec_call_array_proto_join_4_3 v3 v4 v6) := by
  have fields := inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3
  have arg := (total_spec_to_string_1 _ (total_value_prim_1 _ (total_prim_string_1 _ total_lit2.2).2).2).2
  have out : v6.val.ok = true := previousAnswer d2 ⟨i1,i2,arg⟩
  exact total_spec_call_array_proto_join_4_3 _ _ _ (first fields) (first (rest fields)) out

theorem repair_join_other (cfg : Input) (v0 : E .t_state) (v2 : E .t_execution_ctx) (v3 : E .t_object_loc) (v4 : E .t_int) (v6 : E .t_out) (v7 : E .t_value) (i1 : v0.val.ok = true) (i2 : v2.val.ok = true) (i3 : (@F.spec_call_array_proto_join_3_3 v3 v4 v7).val.ok = true) (d2 : Previous cfg (.expr v0 v2 (F.spec_to_string_1 v7) v6)) : Safe (@F.spec_call_array_proto_join_4_3 v3 v4 v6) := by
  have fields := inputs "spec_call_array_proto_join_3" [v3.val,v4.val,v7.val] i3
  have arg := (total_spec_to_string_1 _ (first (rest (rest fields)))).2
  have out : v6.val.ok = true := previousAnswer d2 ⟨i1,i2,arg⟩
  exact total_spec_call_array_proto_join_4_3 _ _ _ (first fields) (first (rest fields)) out

theorem repair_eval_body (cfg : Input) (v0 : E .t_string) (v1 : E .t_bool) (v2 : E .t_prog) (v4 : E .t_execution_ctx) (v5 : E .t_bool) (i3 : (@F.spec_call_global_eval_1_2 v5 (@F.value_prim_1 (@F.prim_string_1 v0))).val.ok = true) (g1 : parses cfg v0 v1 v2) (extra1 : Execution.validEvalFlag v5 v4 v1) (table : ParserOK cfg) : Safe (@F.funcbody_intro_2 v2 v0) := by
  have programOk := parsedClean table g1 extra1
  exact total_funcbody_intro_2 _ _ programOk (evalOperands i3).2

theorem repair_eval_next (cfg : Input) (v0 : E .t_string) (v1 : E .t_bool) (v2 : E .t_prog) (v4 : E .t_execution_ctx) (v5 : E .t_bool) (g1 : parses cfg v0 v1 v2) (extra1 : Execution.validEvalFlag v5 v4 v1) (table : ParserOK cfg) : Safe (@F.spec_call_global_eval_2_1 v2) := by
  have programOk := parsedClean table g1 extra1
  exact total_spec_call_global_eval_2_1 _ programOk

theorem repair_eval_enter (cfg : Input) (v0 : E .t_string) (v1 : E .t_bool) (v2 : E .t_prog) (v4 : E .t_execution_ctx) (v5 : E .t_bool) (i3 : (@F.spec_call_global_eval_1_2 v5 (@F.value_prim_1 (@F.prim_string_1 v0))).val.ok = true) (g1 : parses cfg v0 v1 v2) (extra1 : Execution.validEvalFlag v5 v4 v1) (table : ParserOK cfg) : Safe (@F.spec_entering_eval_code_3 v5 (@F.funcbody_intro_2 v2 v0) (@F.spec_call_global_eval_2_1 v2)) := by
  have body := repair_eval_body cfg v0 v1 v2 v4 v5 i3 g1 extra1 table
  have next := repair_eval_next cfg v0 v1 v2 v4 v5 g1 extra1 table
  exact total_spec_entering_eval_code_3 _ _ _ (evalOperands i3).1 body.2 next.2

end JsProof.JSCert.Typed.Total.Site
