import JPreservationWithLiteral

/-!
GetValue is invoked on the normal result from the new store. Reuse
the standard non-reference result theorem there, without substituting
the initial store for the allocator's post-state.
-/
namespace JsProof.JSCert.Typed.Invariant.WithStmt
open Concrete Total Total.Heap Window Control
open Script.Global (Ptr Expression quiet quiet_normal)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out} {e : Expression}
variable {s t c x y z : T} {n : Nat}
abbrev Query := E (.request .t_value)
variable {req : Query} {r : Branch.Receipt}

theorem Prepared.read_only (h : Prepared st.val n) (bridge : Projects (Execution.Derives cfg))
    (hc : Context st.val cx.val) (d : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value_1" [normalOut h.store.val (address n)]) :
    r.val = answer h.store.val (address n) := by
  cases at_spec_expr_get_value_1 d code
      (quiet_normal rfl h.final (.value h.value)) with
  | red_spec_expr_get_value_1 _ post _ v _ tail =>
    obtain ⟨state,value⟩ := Shape.read_slot v.property (.value h.value) h.final
      (singleton (unwrap r725 code).2)
    have actual : post = h.store := Subtype.ext state
    rw [actual] at tail
    have commandEq : command (.spec h.store cx (F.spec_get_value_1 v) r) =
        .run h.store.val cx.val (.request .t_value) (.node "spec_get_value" [address n]) := by
      change Command.run _ _ _ (op {} "spec_get_value" [v.val]) = _
      rw [value,node_eq r762 (single_ok h.value.clean)]
    exact ((Fetch.get h.value).exact_all h.final (hc.later h.later)
      commandEq (bridge.trace tail)).2.2

theorem Prepared.fetch_only (h : Prepared st.val n) (bridge : Projects (Execution.Derives cfg))
    (hc : Context st.val cx.val) (d : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = .node "spec_expr_get_value" [literal.val]) :
    r.val = answer h.store.val (address n) := by
  cases at_spec_expr_get_value d code (quiet rfl) with
  | red_spec_expr_get_value _ _ _ created _ object tail =>
    have done := h.literal_only object (singleton (unwrap r724 code).2)
    apply h.read_only bridge hc tail
    change op {} "spec_expr_get_value_1" [created.val] = _
    rw [done,h.out_eq]
    exact node_eq r725 (single_ok (normal_ok h.final h.value))

theorem Prepared.fetch (h : Prepared st.val n) :
    Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 literal)
      (F.ret_2 h.store (boxed n))) :=
  .red_spec_expr_get_value _ _ _ h.out _ (h.literal_iff.mpr rfl)
    (.red_spec_expr_get_value_1 st h.store cx (F.resvalue_value_1 (boxed n)) _
      (.red_spec_ref_get_value_value h.store cx (boxed n)))

end JsProof.JSCert.Typed.Invariant.WithStmt
