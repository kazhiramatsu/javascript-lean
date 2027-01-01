import JSiteFaultBoundary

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

end JsProof.JSCert.Typed.Total.Site
