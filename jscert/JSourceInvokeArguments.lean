import JSourceInvokeList

/-! Public list judgment. The iff fixes both argument values and
their post-state, and the existence direction builds all child runs. -/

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

theorem Ordered.request (h : Ordered cfg cx st es post vs) :
    (F.spec_list_expr_1 (terms es)).val = .node "spec_list_expr" [tree es] := by
  change op {} _ [(terms es).val] = _
  rw [h.code]
  exact node_eq r769 (single_ok h.clean)

theorem Ordered.query (h : Ordered cfg cx st es post vs) :
    Query cfg st cx (.seq .t_value) (.node "spec_list_expr" [tree es])
      (answer post.val (Formal.argv vs)) := by
  have empty : Formal.Values st.val [] := by intro _ mem; cases mem
  constructor
  · obtain ⟨result,eq,child⟩ := h.collectRun empty (a := F.nil_0) nil_eq
    exact ⟨_,_,h.request,returned h.final h.values (args := result) eq,
      .red_spec_list_expr st cx (terms es) _ child⟩
  · intro p r run shape
    cases Local.at_spec_list_expr run shape (quiet rfl) with
    | red_spec_list_expr _ _ xs _ child =>
      apply h.collectForce empty child
      change op {} _ [(@F.nil_0 .t_value).val,xs.val] = _
      rw [nil_eq,singleton (unwrap r769 shape).2]
      exact node_eq r770 (both_ok Catch.nil_ok h.clean)

theorem Ordered.iff (h : Ordered cfg cx st es post vs) :
    Execution.Derives cfg (.spec st cx (F.spec_list_expr_1 (terms es)) reply) ↔
      reply.val = answer post.val (Formal.argv vs) :=
  h.query.iff h.request

theorem Ordered.run (h : Ordered cfg cx st es post vs) :
    Execution.Derives cfg (.spec st cx (F.spec_list_expr_1 (terms es))
      (F.ret_2 post h.values.terms)) :=
  h.iff.mpr (returned h.final h.values rfl)

theorem Ordered.observed (h : Ordered cfg cx st es post vs) :
    Execution.Derives cfg (.spec st cx (F.spec_list_expr_1 (terms es))
      (F.ret_2 after args)) ↔ after = post ∧ args.val = Formal.argv vs := by
  rw [h.iff]
  constructor
  · intro seen
    obtain ⟨same,items⟩ := read_answer seen
    exact ⟨Subtype.ext same,items⟩
  · rintro ⟨rfl,items⟩
    exact returned h.final h.values items

end JsProof.JSCert.Source.Invoke

#print axioms JsProof.JSCert.Source.Invoke.Ordered.request
#print axioms JsProof.JSCert.Source.Invoke.Ordered.query
#print axioms JsProof.JSCert.Source.Invoke.Ordered.iff
#print axioms JsProof.JSCert.Source.Invoke.Ordered.run
#print axioms JsProof.JSCert.Source.Invoke.Ordered.observed
