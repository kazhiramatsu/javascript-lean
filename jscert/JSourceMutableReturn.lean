import JSourceMutableBehavior

/-! Return preserves the result of a lexical read in the input store. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

open Concrete Typed
open Typed.Total Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open ForLoop.Reference (labels)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Concrete.Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {v : Flow.Val} {n : Nat}

variable {post : E .t_state} {b jump : Bool}

open Local
variable {x y : T} {out : E .t_out} {p : E .t_ext_stat}

theorem Param.return_force (read : Local.Evaluation cfg st cx x st y)
    (d : Execution.Derives cfg (.stat st cx p out))
    (code : p.val = .node "stat_return" [present x]) :
    out.val = done st.val (Concrete.result "return" y) := by
  cases d with
  | infer rule children =>
    have action := execution_action rule
    clear rule
    cases action with
    | other skip =>
      change watch p.val.tag = false at skip
      rw [code] at skip
      exact False.elim ((by decide : true ≠ false) skip)
    | red_stat_abort _ _ _ _ extracts guard _ =>
      have ok := single_arg (k := "abort") (v := out.val)
        (by rw [show op {} "abort" [out.val] = yes from guard]; exact Primitive.clean (.boolean true))
      have same : op {} "out_of_ext_stat" [p.val] = op {} "Some" [out.val] :=
        congrArg Subtype.val extracts
      rw [node_eq r70 (single_ok ok)] at same
      rw [compute_eq r378 (node_inputs same) rfl,code] at same
      change absent = .node "Some" [out.val] at same
      exact False.elim ((by decide : ("None" : String) ≠ "Some") (T.node.inj same).1)
    | red_stat_return_none =>
      exact False.elim ((by decide : ("None" : String) ≠ "Some") (unwrap r69 (singleton (unwrap r936 code).2)).1)
    | red_stat_return_some _ _ expr o ans =>
      have input := singleton (unwrap r70 (singleton (unwrap r936 code).2)).2
      have got := read.force (children _ (.head _)) input
      have tail : Window.Agrees st.val cx.val (F.stat_return_1_1 ans).val out.val :=
        (execution_trace (children _ (.tail _ (.head _)))).agrees
      have stable : Concrete.asVal y = y := Shape.canonical read.data.property
      have raw : Typed.Invariant.Value st.val (Concrete.asVal y) := by
        rw [stable]
        exact read.result
      have endCode : (F.stat_return_1_1 ans).val = .node "stat_return_1" [answer st.val y] := by
        change op {} "stat_return_1" [ans.val] = _
        rw [got]
        exact node_eq r937 (single_ok (answer_ok read.state raw))
      have exactValue := tail read.state read.context (.returnValue raw) endCode
      rw [stable] at exactValue
      exact exactValue
    | red_stat_expr =>
      exact False.elim ((by decide : ("stat_expr" : String) ≠ "stat_return") (unwrap r918 code).1)
    | red_stat_expr_1 =>
      exact False.elim ((by decide : ("stat_expr_1" : String) ≠ "stat_return") (unwrap r919 code).1)
    | red_stat_continue =>
      exact False.elim ((by decide : ("stat_continue" : String) ≠ "stat_return") (unwrap r908 code).1)
    | red_stat_break =>
      exact False.elim ((by decide : ("stat_break" : String) ≠ "stat_return") (unwrap r907 code).1)
    | red_stat_return_1 =>
      exact False.elim ((by decide : ("stat_return_1" : String) ≠ "stat_return") (unwrap r937 code).1)
    | red_stat_throw =>
      exact False.elim ((by decide : ("stat_throw" : String) ≠ "stat_return") (unwrap r960 code).1)
    | red_stat_throw_1 =>
      exact False.elim ((by decide : ("stat_throw_1" : String) ≠ "stat_return") (unwrap r961 code).1)
    | red_stat_try_5_finally_result =>
      exact False.elim ((by decide : ("stat_try_5" : String) ≠ "stat_return") (unwrap r967 code).1)
    | red_stat_debugger =>
      exact False.elim ((by decide : ("stat_debugger" : String) ≠ "stat_return") (unwrap r909 code).1)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Param.return_force
