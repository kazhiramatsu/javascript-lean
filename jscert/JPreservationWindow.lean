import JPreservationTransfer
import JExecution

/-!
The projection below keeps the actual children of each selected rule.
An untracked head may take an arbitrary step. Successful theorems must
exclude that case using only the input and the concrete operator tag.
-/
namespace JsProof.JSCert.Typed.Invariant.Window
open Concrete Total
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
set_option backward.match.sparseCases false

def watch : String → Bool
  | "expr_this" | "expr_literal" | "stat_debugger" | "stat_break" | "stat_continue"
  | "stat_return" | "stat_return_1" | "stat_throw" | "stat_throw_1" | "stat_expr"
  | "stat_expr_1" | "spec_get_value" | "spec_expr_get_value" | "spec_expr_get_value_1"
  | "prog_intro" | "spec_returns" | "stat_try_5"
  | "spec_to_boolean" | "spec_expr_get_value_conv"
  | "spec_expr_get_value_conv_1" | "spec_expr_get_value_conv_2"
  | "spec_env_record_create_mutable_binding"
  | "spec_env_record_create_mutable_binding_1"
  | "spec_env_record_create_set_mutable_binding"
  | "spec_env_record_create_set_mutable_binding_1"
  | "spec_env_record_set_mutable_binding"
  | "spec_env_record_set_mutable_binding_1" => true
  | _ => false

def head : Judgment → String
  | .javascript _ _ => "javascript"
  | .expr _ _ e _ => e.val.tag
  | .stat _ _ e _ => e.val.tag
  | .prog _ _ e _ => e.val.tag
  | .spec _ _ e _ => e.val.tag

theorem outside {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"node")) (skip : watch k = false) :
    watch (op {} k xs).tag = false := by
  cases ok : xs.all T.ok with
  | true => rw [node_eq r ok]; exact skip
  | false =>
    have bad : op {} k xs = .fault k := by simp [op,ok]
    rw [bad]
    rfl
theorem out0 {k : String} (r : route k 0 = some (k,0,"node")) (skip : watch k = false) :
    watch (op {} k []).tag = false := outside r skip

theorem out1 {k : String} (r : route k 1 = some (k,1,"node")) (skip : watch k = false) (x0 : T) :
    watch (op {} k [x0]).tag = false := outside r skip

theorem out2 {k : String} (r : route k 2 = some (k,2,"node")) (skip : watch k = false) (x0 x1 : T) :
    watch (op {} k [x0,x1]).tag = false := outside r skip

theorem out3 {k : String} (r : route k 3 = some (k,3,"node")) (skip : watch k = false) (x0 x1 x2 : T) :
    watch (op {} k [x0,x1,x2]).tag = false := outside r skip

theorem out4 {k : String} (r : route k 4 = some (k,4,"node")) (skip : watch k = false) (x0 x1 x2 x3 : T) :
    watch (op {} k [x0,x1,x2,x3]).tag = false := outside r skip

theorem out5 {k : String} (r : route k 5 = some (k,5,"node")) (skip : watch k = false) (x0 x1 x2 x3 x4 : T) :
    watch (op {} k [x0,x1,x2,x3,x4]).tag = false := outside r skip

theorem out6 {k : String} (r : route k 6 = some (k,6,"node")) (skip : watch k = false) (x0 x1 x2 x3 x4 x5 : T) :
    watch (op {} k [x0,x1,x2,x3,x4,x5]).tag = false := outside r skip

theorem out7 {k : String} (r : route k 7 = some (k,7,"node")) (skip : watch k = false) (x0 x1 x2 x3 x4 x5 x6 : T) :
    watch (op {} k [x0,x1,x2,x3,x4,x5,x6]).tag = false := outside r skip

theorem out8 {k : String} (r : route k 8 = some (k,8,"node")) (skip : watch k = false) (x0 x1 x2 x3 x4 x5 x6 x7 : T) :
    watch (op {} k [x0,x1,x2,x3,x4,x5,x6,x7]).tag = false := outside r skip

theorem out9 {k : String} (r : route k 9 = some (k,9,"node")) (skip : watch k = false) (x0 x1 x2 x3 x4 x5 x6 x7 x8 : T) :
    watch (op {} k [x0,x1,x2,x3,x4,x5,x6,x7,x8]).tag = false := outside r skip

theorem out10 {k : String} (r : route k 10 = some (k,10,"node")) (skip : watch k = false) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : T) :
    watch (op {} k [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9]).tag = false := outside r skip

end JsProof.JSCert.Typed.Invariant.Window
