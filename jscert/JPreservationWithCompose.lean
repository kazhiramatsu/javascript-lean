import JPreservationWithEnvironment
import JPreservationSwitchFields

/-!
Composition with any proved body. The continuation uses the extended
lexical environment and carries all further mutations and transfers
out of the statement. The structural rules are independent of source
strictness. A parser must reject with in strict source.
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

variable {p : Stmt} {v : T}

def command (body : T) := T.node "stat_with" [literal.val,body]

def Prepared.post (h : Prepared st.val n) (hc : Context st.val cx.val) : St :=
  ⟨_,.second (h.typed_pair hc)⟩

def Prepared.ctx (h : Prepared st.val n) (hc : Context st.val cx.val) : Ctx :=
  ⟨_,h.typed_ctx hc⟩

def Prepared.chain (h : Prepared st.val n) (hc : Context st.val cx.val) : E (.seq .t_env_loc) :=
  ⟨_,.first (h.typed_pair hc)⟩

theorem Prepared.environment_eq (h : Prepared st.val n) (hc : Context st.val cx.val) :
    F.sym42 (h.chain hc) (h.post hc) =
      F.lexical_env_alloc_object_4 h.store (F.execution_ctx_lexical_env_1 cx) (pointer n)
        F.provide_this_true_0 := by
  apply Subtype.ext
  change op {} "," [prefixChain cx.val n,enteredState st.val n] =
    op {} "lexical_env_alloc_object" [allocated st.val n,
      op {} "execution_ctx_lexical_env" [cx.val],address n,F.provide_this_true_0.val]
  rw [h.lex hc,provide,h.allocate_env hc]
  exact node_eq r42 (both_ok (Catch.chain_clean h.state hc _) h.entered.clean)

theorem Prepared.active (h : Prepared st.val n) (hc : Context st.val cx.val)
    (body : Effect cfg (enteredState st.val n) (enteredContext cx.val n) p.val t v)
    (result : o.val = done t v) :
    Switch.Exact cfg st cx (F.stat_with_1_2 p h.receipt) o := by
  have called : Execution.Derives cfg (.stat (h.post hc) (h.ctx hc) p o) := by
    apply Runs.typed
    rw [result]
    exact body.witness
  have run := Execution.Derives.red_stat_with_1 st h.store (h.post hc) cx p (pointer n) o
    _ (h.chain hc) (h.ctx hc) rfl (h.environment_eq hc) (Subtype.ext (h.context_eq hc).symm) called
  have clean : h.receipt.val.ok = true := by
    rw [h.receipt_eq]
    exact answer_ok (x := address n) h.final h.value
  refine Switch.direct (node_eq r982 (both_ok body.source.clean clean)) (by decide)
    (i := .stat_with_1) rfl ?_ run ?_
  · rw [h.receipt_eq]; rfl
  intro term out code action
  cases action with
  | red_stat_with_1 _ s after _ command l _ old new ctx lex push setup child =>
    obtain ⟨rfl,received⟩ := Switch.fields2 (unwrap r982 code).2
    obtain ⟨rfl,rfl⟩ := h.receipt_injective (congrArg Subtype.val received)
    rw [lex,← h.environment_eq hc] at push
    have shape : op {} "," [(h.chain hc).val,(h.post hc).val] =
        pair (prefixChain cx.val n) (enteredState st.val n) :=
      node_eq r42 (both_ok (Catch.chain_clean h.state hc _) h.entered.clean)
    have seen := (congrArg Subtype.val push).trans shape
    obtain ⟨chain,store⟩ := pair_args (unwrap r42 seen).2
    have updated : ctx.val = enteredContext cx.val n := by
      rw [setup]
      change op {} "execution_ctx_with_lex" [cx.val,new.val] = _
      rw [chain,h.context_eq hc]
    exact Subtype.ext ((body.force (Runs.adjust child store updated rfl rfl)).trans result.symm)

theorem Prepared.exact (h : Prepared st.val n) (bridge : Projects (Execution.Derives cfg))
    (hc : Context st.val cx.val)
    (body : Effect cfg (enteredState st.val n) (enteredContext cx.val n) p.val t v)
    (result : o.val = done t v) :
    Switch.Exact cfg st cx (F.stat_with_2 literal p) o := by
  have step := h.active hc body result
  refine Switch.direct (node_eq r981 (both_ok literal_source.clean body.source.clean))
    (by decide) (i := .stat_with) rfl rfl
    (.red_stat_with _ _ _ _ _ _ h.evaluate step.run) ?_
  intro term out code action
  cases action with
  | red_stat_with _ _ x stmt _ _ select child =>
    obtain ⟨eq,rfl⟩ := Switch.fields2 (unwrap r981 code).2
    rw [eq] at select
    rw [(h.request_iff bridge hc).mp select] at child
    exact step.unique child

theorem command_source (src : Source .t_stat x) : Source .t_stat (command x) :=
  .node rfl (.group31 .stat_with_2) r981 (.args literal_source (.args src .noArgs))

theorem Prepared.compose (h : Prepared st.val n) (bridge : Projects (Execution.Derives cfg))
    (hc : Context st.val cx.val)
    (body : Effect cfg (enteredState st.val n) (enteredContext cx.val n) x t v) :
    Effect cfg st.val cx.val (command x) t v := by
  let result := terminal ⟨t,body.typed⟩ v body.final body.result
  let stmt : Stmt := ⟨x,body.statement⟩
  have full := h.exact (o := result) (p := stmt) bridge hc body rfl
  have code : (F.stat_with_2 literal stmt).val = command x :=
    node_eq r981 (both_ok literal_source.clean body.source.clean)
  refine ⟨h.state,hc,command_source body.source,code ▸ (F.stat_with_2 literal stmt).property,
    body.final,body.typed,(h.preserved.later h.state).trans body.frame,body.result,
    Runs.adjust full.run rfl rfl code rfl,?_⟩
  intro out run
  rw [← code] at run
  obtain ⟨z,same,proof⟩ := Runs.project (s := st) (c := cx) (e := F.stat_with_2 literal stmt) run
  exact same.symm.trans (congrArg Subtype.val (full.unique proof))

end JsProof.JSCert.Typed.Invariant.WithStmt
