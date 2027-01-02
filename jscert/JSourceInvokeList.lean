import JSourceInvokeTerms

/-! Relate argument evaluation to the actual spec_list_expr judgments.
The accumulator is arbitrary. Inverting ret recovers both the result
and the next heap before recursing into the remaining expressions. -/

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

def collect (prior : List Flow.Val) (es : List (E .t_expr)) :=
  T.node "spec_list_expr_1" [Formal.argv prior,tree es]

theorem extended (acc : Formal.Values st.val prior)
    (step : Evaluation cfg st cx p.val mid (.val v)) :
    Formal.Values mid.val (prior ++ [v]) := by
  intro a ha
  rcases List.mem_append.mp ha with mem | mem
  · exact acc.later step.frame a mem
  · exact (List.mem_singleton.mp mem).symm ▸ step.result

theorem Ordered.collectRun (h : Ordered cfg cx st es post vs)
    (acc : Formal.Values st.val prior) (eq : a.val = Formal.argv prior) :
    ∃ result : E (.seq .t_value), result.val = Formal.argv (prior ++ vs) ∧
      Execution.Derives cfg (.spec st cx (F.spec_list_expr_1_2 a (terms es))
        (F.ret_2 post result)) := by
  induction h generalizing prior a with
  | nil =>
    exact ⟨a,by rw [List.append_nil,eq],.red_spec_list_expr_1_nil _ _ _⟩
  | @cons st mid post p v es vs step tail ih =>
    have added := snoc (item := step.data) (v := v) acc eq rfl
    obtain ⟨result,code,child⟩ := ih (extended acc step) added
    rw [List.append_assoc,List.singleton_append] at code
    exact ⟨result,code,.red_spec_list_expr_1_cons st cx a (terms es) p _ _ step.run
      (.red_spec_list_expr_2 st mid cx step.data a (terms es) _ child)⟩

theorem collect_after (acc : Formal.Values st.val prior)
    (step : Evaluation cfg st cx p.val mid (.val v))
    (ok : (tree es).ok = true)
    (run : Execution.Derives cfg (.spec st cx q reply))
    (shape : q.val = .node "spec_list_expr_2" [Formal.argv prior,answer mid.val (.val v),tree es]) :
    ∃ next, Execution.Derives cfg (.spec mid cx next reply) ∧
      next.val = collect (prior ++ [v]) es := by
  cases Local.at_spec_list_expr_2 run shape (quiet rfl) with
  | red_spec_list_expr_2 _ next _ item a terms _ child =>
    obtain ⟨prefixEq,result,tailEq⟩ := triple (unwrap r771 shape).2
    obtain ⟨same,itemEq⟩ := read_answer result
    rw [show next = mid from Subtype.ext same] at child
    have write := snoc (a := a) (item := item) acc prefixEq itemEq
    refine ⟨_,child,?_⟩
    change op {} _ [(F.sym38 a item).val,terms.val] = _
    rw [write,tailEq]
    exact node_eq r770 (both_ok (extended acc step).list.2 ok)

theorem more_args (acc : Formal.Values st.val prior)
    (step : Evaluation cfg st cx p.val mid (.val v))
    (tail : Ordered cfg cx mid es post vs)
    (run : Execution.Derives cfg (.spec st cx q reply))
    (shape : q.val = .node "spec_list_expr_2" [Formal.argv prior,answer mid.val (.val v),tree es]) :
    ∃ next, Execution.Derives cfg (.spec mid cx next reply) ∧
      next.val = collect (prior ++ [v]) es :=
  collect_after acc step tail.clean run shape

theorem Ordered.collectForce (h : Ordered cfg cx st es post vs)
    (acc : Formal.Values st.val prior)
    (run : Execution.Derives cfg (.spec st cx q reply)) (shape : q.val = collect prior es) :
    reply.val = answer post.val (Formal.argv (prior ++ vs)) := by
  induction h generalizing prior q with
  | nil state =>
    unfold collect at shape
    cases Local.at_spec_list_expr_1 run shape (quiet rfl) with
    | red_spec_list_expr_1_nil _ _ vals =>
      rw [List.append_nil]
      exact returned state acc (pair_args (unwrap r770 shape).2).1
    | red_spec_list_expr_1_cons _ _ _ xs head _ _ _ _ =>
      exact False.elim (nonempty (head := head) (xs := xs) (pair_args (unwrap r770 shape).2).2)
  | @cons st mid post p v es vs step tail ih =>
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
      obtain ⟨_,restRun,restEq⟩ := more_args acc step tail child code
      have all := ih (extended acc step) restRun restEq
      rw [List.append_assoc,List.singleton_append] at all
      exact all

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.extended
#print axioms JsProof.JSCert.Source.Invoke.Ordered.collectRun
#print axioms JsProof.JSCert.Source.Invoke.collect_after
#print axioms JsProof.JSCert.Source.Invoke.more_args
#print axioms JsProof.JSCert.Source.Invoke.Ordered.collectForce
