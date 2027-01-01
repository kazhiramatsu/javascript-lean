import JPreservationBranchPlan

/-!
Four actions for the conversion protocol. Each continuation consumes the
previous action's actual result. The inner conversion is applied to the
value, and the final Boolean is read from a normal completion.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s c e o k v work t x : T}

theorem base_action (guard : x = op {} "convert_value_to_boolean" [v]) :
    Check s c (op {} "spec_to_boolean" [v]) (op {} "out_ter"
      [s,op {} "res_normal" [op {} "resvalue_value" [op {} "value_prim" [op {} "prim_bool" [x]]]]]) := by
  refine onStage .asBoolean [v] r864 ?_
  intro ys expected hs _ plan args
  cases plan with
  | @base y value =>
    cases singleton args
    rw [guard,convert value,to_value]
    exact emit_value (v := flag (truth v)) hs (.primitive (.boolean _))

theorem query_action (first : Agrees s c (op {} "spec_expr_get_value" [e]) work)
    (next : Check s c (op {} "spec_expr_get_value_conv_1" [k,work]) o) :
    Check s c (op {} "spec_expr_get_value_conv" [k,e]) o := by
  refine onStage .query [k,e] r726 ?_
  intro ys expected hs hc plan args
  cases plan with
  | @atom a y term unique =>
    obtain ⟨rfl,rfl⟩ := pair_args args
    have result := first hs hc (.read term) (node_eq r724 (single_ok term.source.clean))
    rw [result.exact unique] at next
    have value := term.value hc
    have ok : (answer s y).ok = true := by rw [answer,T.ok]; exact both_ok hs.clean value.clean
    exact next hs hc (.got value) (node_eq r727 (both_ok conversion_clean ok))

theorem convert_action (first : Check t c (op {} "apply" [k,x]) work)
    (next : Check s c (op {} "spec_expr_get_value_conv_2" [work]) o) :
    Check s c (op {} "spec_expr_get_value_conv_1" [k,op {} "ret" [t,x]]) o := by
  refine onStage .convert [k,op {} "ret" [t,x]] r727 ?_
  intro ys expected hs hc plan args
  cases plan with
  | @got y value =>
    obtain ⟨rfl,reply⟩ := pair_args args
    obtain ⟨rfl,rfl⟩ := read_answer reply
    have actual := first hs hc (.base value) (invoke value)
    rw [actual] at next
    exact next hs hc (.finish _) (node_eq r728 (single_ok (normal_ok hs (.primitive (.boolean _)))))

theorem finish_action :
    Check s c (op {} "spec_expr_get_value_conv_2" [op {} "out_ter"
      [t,op {} "res_normal" [op {} "resvalue_value" [x]]]]) (op {} "vret" [t,x]) := by
  refine onStage .emit [op {} "out_ter" [t,op {} "res_normal" [op {} "resvalue_value" [x]]]] r728 ?_
  intro ys expected hs _ plan args
  cases plan with
  | finish b =>
    obtain ⟨rfl,raw⟩ := read_bool (singleton args)
    rw [read_bool_exact raw]
    exact return_flag hs b

end JsProof.JSCert.Typed.Invariant.Branch
