import JSourceInvokeInterrupted

/-! The prefix accumulator and suffix are recovered by inversion.
Returning an abrupt reply is both possible and the only derivable result. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Invoke

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit bit_out atom_clean text_clean arguments spelling)
open WithStmt (pointer pointer_clean)
open WithStmt (boxed boxed_value)
open Script.Global (nil_eq)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post after : St} {cx : Ctx} {scope : Local.Path}
  {source : E .t_string} {vs more prior : List Flow.Val} {cmds : List Param.Command}
  {n i : Nat} {e : Expression} {out : Out} {v : Flow.Val} {p : E .t_expr}
  {es rest : List (E .t_expr)} {xs : E (.seq .t_expr)} {args : E (.seq .t_value)}
  {s t x y : T}
variable {a : E (.seq .t_value)} {q : E (.request (.seq .t_value))}
  {reply : E (.reply (.seq .t_value))} {item : E .t_value}
variable {raised : Out} {z : T} {suffix : List (E .t_expr)}
open Typed.Routing

theorem Interrupted.force (h : Interrupted cfg cx st es raised)
    (acc : Formal.Values st.val prior)
    (run : Execution.Derives cfg (.spec st cx q reply)) (shape : q.val = collect prior es) :
    reply = abnormal (.seq .t_value) raised := by
  induction h generalizing prior q with
  | @now st p raised rest bad ok =>
    unfold collect at shape
    cases Local.at_spec_list_expr_1 run shape (quiet rfl) with
    | red_spec_list_expr_1_nil =>
      exact False.elim (not_nil (p := p) (es := rest) (pair_args (unwrap r770 shape).2).2)
    | red_spec_list_expr_1_cons _ _ vals xs head seen _ read child =>
      obtain ⟨prefixEq,restEq⟩ := pair_args (unwrap r770 shape).2
      obtain ⟨headEq,xsEq⟩ := read_cons (head := head) (xs := xs) (p := p) (es := rest) restEq
      rw [headEq] at read
      rw [(bad.iff _).mp read,show xs = terms rest from Subtype.ext (xsEq.trans (encode ok).symm)] at child
      exact (stop_head bad.jump acc prefixEq ok).mp child
  | @later st mid p v es raised step tail ih =>
    unfold collect at shape
    cases Local.at_spec_list_expr_1 run shape (quiet rfl) with
    | red_spec_list_expr_1_nil =>
      exact False.elim (not_nil (p := p) (es := es) (pair_args (unwrap r770 shape).2).2)
    | red_spec_list_expr_1_cons _ _ vals xs head seen _ read child =>
      obtain ⟨prefixEq,rest⟩ := pair_args (unwrap r770 shape).2
      obtain ⟨headEq,xsEq⟩ := read_cons (head := head) (xs := xs) (p := p) (es := es) rest
      have input : seen.val = answer mid.val (.val v) := step.force read (congrArg Subtype.val headEq)
      have code : (F.spec_list_expr_2_3 vals seen xs).val =
          .node "spec_list_expr_2" [Formal.argv prior,answer mid.val (.val v),tree es] := by
        change op {} _ [vals.val,seen.val,xs.val] = _
        rw [prefixEq,input,xsEq]
        exact node_eq r771 (three_ok acc.list.2
          (answer_ok step.final (by rw [Value_asVal step.result]; exact step.result)) tail.clean)
      obtain ⟨_,restRun,restEq⟩ := collect_after acc step tail.clean child code
      exact ih (extended acc step) restRun restEq

theorem Interrupted.iff (h : Interrupted cfg cx st es raised) :
    Execution.Derives cfg (.spec st cx (F.spec_list_expr_1 (terms es)) reply) ↔
      reply = abnormal (.seq .t_value) raised := by
  have empty : Formal.Values st.val [] := by intro _ mem; cases mem
  constructor
  · intro run
    have shape : (F.spec_list_expr_1 (terms es)).val = .node "spec_list_expr" [tree es] := by
      change op {} _ [(terms es).val] = _
      rw [h.code]
      exact node_eq r769 (single_ok h.clean)
    generalize F.spec_list_expr_1 (terms es) = req at shape run
    cases Local.at_spec_list_expr run shape (quiet rfl) with
    | red_spec_list_expr _ _ xs _ child =>
      apply h.force empty child
      change op {} _ [(@F.nil_0 .t_value).val,xs.val] = _
      rw [nil_eq,singleton (unwrap r769 shape).2]
      exact node_eq r770 (both_ok Catch.nil_ok h.clean)
  · rintro rfl
    exact .red_spec_list_expr _ _ _ _ (h.run empty nil_eq)

theorem Interrupted.no_args (h : Interrupted cfg cx st es raised)
    (endState : St) (args : E (.seq .t_value)) :
    ¬ Execution.Derives cfg (.spec st cx (F.spec_list_expr_1 (terms es))
      (F.ret_2 endState args)) :=
  fun run => abnormal_not_ret (raised := raised) _ _ (congrArg Subtype.val (h.iff.mp run))

theorem Interrupted.excludes (h : Interrupted cfg cx st es raised) (other : Ordered cfg cx st es post vs) :
    False := h.no_args _ _ other.run

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Interrupted.force
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.iff
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.no_args
#print axioms JsProof.JSCert.Source.Invoke.Interrupted.excludes
