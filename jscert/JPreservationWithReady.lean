import JPreservationWithConvert

/-! The exact location and post-store, including the read-only conversion
    step, are determined before the with environment is installed. -/
namespace JsProof.JSCert.Typed.Invariant.WithStmt
open Concrete Total Total.Heap Window Control
open Script.Global (Ptr Expression quiet quiet_normal)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out} {e : Expression}
variable {s t c x y z : T} {n : Nat}
variable {req : Query} {r : Branch.Receipt}

def request := F.spec_expr_get_value_conv_2 F.spec_to_object_0 literal

theorem request_eq : request.val = .node "spec_expr_get_value_conv" [conversion,literal.val] := by
  change op {} "spec_expr_get_value_conv" [F.spec_to_object_0.val,literal.val] = _
  rw [callable]
  exact node_eq r726 (both_ok (Script.Global.atom_clean _) literal_source.clean)

theorem Prepared.evaluated (h : Prepared st.val n) (bridge : Projects (Execution.Derives cfg))
    (hc : Context st.val cx.val) (d : Execution.Derives cfg (.spec st cx req r))
    (code : req.val = request.val) : r = h.receipt := by
  rw [request_eq] at code
  cases at_spec_expr_get_value_conv d code (quiet rfl) with
  | red_spec_expr_get_value_conv _ _ expr fn _ value first tail =>
    obtain ⟨called,input⟩ := pair_args (unwrap r726 code).2
    have post : value.val = answer h.store.val (address n) := by
      apply h.fetch_only bridge hc first
      change op {} "spec_expr_get_value" [expr.val] = _
      rw [input]
      exact node_eq r724 (single_ok literal_source.clean)
    apply h.converted tail
    change op {} "spec_expr_get_value_conv_1" [fn.val,value.val] = _
    rw [called,post]
    exact node_eq r727 (both_ok (Script.Global.atom_clean _)
      (answer_ok (x := address n) h.final h.value))

theorem Prepared.evaluate (h : Prepared st.val n) :
    Execution.Derives cfg (.spec st cx request h.receipt) :=
  .red_spec_expr_get_value_conv _ _ _ _ _ _ h.fetch
    (.red_spec_expr_get_value_conv_1 _ _ _ _ _ _ _ convert
      (.red_spec_expr_get_value_conv_2 _ _ _ (boxed n)))

theorem Prepared.receipt_injective (h : Prepared st.val n) {post : St} {l : Ptr}
    (seen : (F.vret_2 post l).val = h.receipt.val) : post = h.store ∧ l = pointer n := by
  rw [h.receipt_eq] at seen
  change op {} "vret" [post.val,(F.value_object_1 l).val] = _ at seen
  rw [compute_eq (v := answer post.val (asVal (F.value_object_1 l).val)) r1018
    (node_inputs seen) rfl] at seen
  obtain ⟨state,value⟩ := pair_args (T.node.inj seen).2
  exact ⟨Subtype.ext state,Subtype.ext (read_as r1015 rfl (same_address value))⟩

theorem Prepared.request_iff (h : Prepared st.val n) (bridge : Projects (Execution.Derives cfg))
    (hc : Context st.val cx.val) :
    Execution.Derives cfg (.spec st cx request r) ↔ r = h.receipt :=
  ⟨fun d => h.evaluated bridge hc d rfl,fun eq => eq.symm ▸ h.evaluate⟩

end JsProof.JSCert.Typed.Invariant.WithStmt
