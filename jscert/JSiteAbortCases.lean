import JSiteAbort

namespace JsProof.JSCert.Typed.Total.Site
open Concrete
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem abort_prog_select (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_prog) (e3 : Invariant.At v0.val v1.val .t_ext_prog v2.val) : Safe (@F.out_of_ext_prog_1 v2) :=
  total_out_of_ext_prog_1 v2 e3.cleanCode (OutSelection.entered rfl e3).positions

theorem abort_prog_test (v2 : E .t_ext_prog) (v3 : E .t_out) (g1 : ((F.out_of_ext_prog_1 v2) = (F.Some_1 v3))) : Safe (@F.abort_1 v3) :=
  total_abort_1 v3 (OutSelection.prog v2 v3 g1).2.1

theorem abort_prog_selected (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_prog) (v3 : E .t_out) (e3 : Invariant.At v0.val v1.val .t_ext_prog v2.val) (g1 : ((F.out_of_ext_prog_1 v2) = (F.Some_1 v3))) : Safe (@F.Some_1 .t_out v3) ∧ Invariant.Outcome v3.val ∧ Invariant.Advances v0.val v3.val :=
  ⟨(@total_Some_1 .t_out v3 (OutSelection.prog v2 v3 g1).2.1),OutSelection.extracted (OutSelection.entered rfl e3) (OutSelection.prog v2 v3 g1).2.2⟩

theorem abort_stat_select (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_stat) (e3 : Invariant.At v0.val v1.val .t_ext_stat v2.val) : Safe (@F.out_of_ext_stat_1 v2) :=
  total_out_of_ext_stat_1 v2 e3.cleanCode (OutSelection.entered rfl e3).positions

theorem abort_stat_test (v2 : E .t_ext_stat) (v3 : E .t_out) (g1 : ((F.out_of_ext_stat_1 v2) = (F.Some_1 v3))) : Safe (@F.abort_1 v3) :=
  total_abort_1 v3 (OutSelection.stat v2 v3 g1).2.1

theorem abort_stat_selected (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_stat) (v3 : E .t_out) (e3 : Invariant.At v0.val v1.val .t_ext_stat v2.val) (g1 : ((F.out_of_ext_stat_1 v2) = (F.Some_1 v3))) : Safe (@F.Some_1 .t_out v3) ∧ Invariant.Outcome v3.val ∧ Invariant.Advances v0.val v3.val :=
  ⟨(@total_Some_1 .t_out v3 (OutSelection.stat v2 v3 g1).2.1),OutSelection.extracted (OutSelection.entered rfl e3) (OutSelection.stat v2 v3 g1).2.2⟩

theorem abort_expr_select (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_expr) (e3 : Invariant.At v0.val v1.val .t_ext_expr v2.val) : Safe (@F.out_of_ext_expr_1 v2) :=
  total_out_of_ext_expr_1 v2 e3.cleanCode (OutSelection.entered rfl e3).positions

theorem abort_expr_test (v2 : E .t_ext_expr) (v3 : E .t_out) (g1 : ((F.out_of_ext_expr_1 v2) = (F.Some_1 v3))) : Safe (@F.abort_1 v3) :=
  total_abort_1 v3 (OutSelection.expr v2 v3 g1).2.1

theorem abort_expr_selected (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E .t_ext_expr) (v3 : E .t_out) (e3 : Invariant.At v0.val v1.val .t_ext_expr v2.val) (g1 : ((F.out_of_ext_expr_1 v2) = (F.Some_1 v3))) : Safe (@F.Some_1 .t_out v3) ∧ Invariant.Outcome v3.val ∧ Invariant.Advances v0.val v3.val :=
  ⟨(@total_Some_1 .t_out v3 (OutSelection.expr v2 v3 g1).2.1),OutSelection.extracted (OutSelection.entered rfl e3) (OutSelection.expr v2 v3 g1).2.2⟩

theorem abort_spec_select (α : Ty) (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.request α)) (e3 : Invariant.At v0.val v1.val (.request α) v2.val) : Safe (@F.out_of_ext_spec_1 α v2) :=
  total_out_of_ext_spec_1 v2 e3.cleanCode (OutSelection.entered rfl e3).positions

theorem abort_spec_test (α : Ty) (v2 : E (.request α)) (v4 : E .t_out) (g1 : ((F.out_of_ext_spec_1 v2) = (F.Some_1 v4))) : Safe (@F.abort_1 v4) :=
  total_abort_1 v4 (OutSelection.spec v2 v4 g1).2.1

theorem abort_spec_erase (α : Ty) (v2 : E (.request α)) (v4 : E .t_out) (token : {t : T // sortOK "Type" t = true}) (g1 : ((F.out_of_ext_spec_1 v2) = (F.Some_1 v4))) : op {} "@specret_out" [token,v4.val] = (abnormal α v4).val ∧ Safe (abnormal α v4) :=
  OutSelection.erased token v4 (OutSelection.spec v2 v4 g1).2.1

theorem abort_spec_selected (α : Ty) (v0 : E .t_state) (v1 : E .t_execution_ctx) (v2 : E (.request α)) (v4 : E .t_out) (e3 : Invariant.At v0.val v1.val (.request α) v2.val) (g1 : ((F.out_of_ext_spec_1 v2) = (F.Some_1 v4))) : Safe (@F.Some_1 .t_out v4) ∧ Invariant.Outcome v4.val ∧ Invariant.Advances v0.val v4.val :=
  ⟨(@total_Some_1 .t_out v4 (OutSelection.spec v2 v4 g1).2.1),OutSelection.extracted (OutSelection.entered rfl e3) (OutSelection.spec v2 v4 g1).2.2⟩

end JsProof.JSCert.Typed.Total.Site
