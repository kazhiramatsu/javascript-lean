import JSourceBindingBody

/-! The allocation and context of red_spec_entering_func_code_3
(JsPrettyRules.v, §10.4.3). The captured scope may be nonempty. Both
environment fields are the extended path, and the receiver is unchanged. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Entering

open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
open Script.Global (Expression quiet quiet_normal six false_bit)
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st fresh mid post ready : St} {cx caller : Ctx}
  {scope lex : Local.Path} {fn : E .t_object_loc} {recvArg : E .t_value} {source : E .t_string}
  {vs : List Flow.Val} {cmds : List Param.Command} {n i : Nat}
  {e k : Expression} {args : E (.seq .t_value)} {out : E .t_out}

structure Layout (st : St) (scope : Local.Path) (recvArg : E .t_value) (n : Nat)
    (lex : Local.Path) (fresh : St) (cx : Ctx) : Prop where
  initial : StateOK st.val
  allocation : Allocation st.val n
  outer : Chain st.val scope.val
  receiver : Typed.Invariant.Value st.val recvArg.val
  path : lex.val = ls (index n :: scope.val.args)
  store : fresh.val = Catch.opened st.val n
  allocated : F.sym42 lex fresh = F.lexical_env_alloc_decl_2 st scope
  context : cx = F.execution_ctx_intro_same_3 lex recvArg F.true_0
  exactContext : cx.val = ctx lex.val lex.val recvArg.val yes
  frame : Binding.Frame fresh cx (index n)

theorem openFrame (state : StateOK st.val) (live : Chain st.val scope.val)
    (recv : Typed.Invariant.Value st.val recvArg.val) (thrower : LiveAccessor st.val (some 73))
    (a : Allocation st.val n) : ∃ lex fresh cx, Layout st scope recvArg n lex fresh cx := by
  have opEq : (F.lexical_env_alloc_decl_2 st scope).val =
      pair (ls (index n :: scope.val.args)) (Catch.opened st.val n) :=
    (compute_eq (k := "lexical_env_alloc_decl") (xs := [st.val,scope.val]) (v := allocEnv st.val scope.val (envDecl nilV))
      r306 (both_ok state.clean (live.clean state)) rfl).trans (a.env_alloc scope.val (envDecl nilV)).1
  have typed : Has (.pair (.seq .t_env_loc) .t_state)
      (pair (ls (index n :: scope.val.args)) (Catch.opened st.val n)) :=
    opEq ▸ (F.lexical_env_alloc_decl_2 st scope).property
  let lex : Local.Path := ⟨_, .first typed⟩
  let fresh : St := ⟨_, .second typed⟩
  let cx := F.execution_ctx_intro_same_3 lex recvArg F.true_0
  have good : StateOK fresh.val := Catch.opened_ok state a
  have outer : Chain fresh.val lex.val := live.push a (envDecl nilV)
  have later : Later st.val fresh.val := (env_frame a (envDecl nilV)).later state
  have ctxEq : cx.val = ctx lex.val lex.val recvArg.val yes := by
    change op {} "execution_ctx_intro_same" [lex.val,recvArg.val,F.true_0.val] = _
    rw [true_bit]
    exact compute_eq r187 (three_ok (outer.clean good) recv.clean yes_clean) rfl
  have frame : Binding.Frame fresh cx (index n) := by
    refine ⟨⟨good, Catch.opened_read a⟩,?_,?_,?_,?_,later.accessor _ thrower⟩
    · rw [ctxEq]
      exact .mk true outer outer ⟨[],rfl⟩ (recv.later later)
    · rw [ctxEq]
      rfl
    · rw [ctxEq]
      exact ⟨scope.val.args,rfl⟩
    · rw [ctxEq]
      exact ⟨scope.val.args,rfl⟩
  have allocated : F.sym42 lex fresh = F.lexical_env_alloc_decl_2 st scope :=
    Subtype.ext ((node_eq (xs := [lex.val,fresh.val]) r42 (both_ok (outer.clean good) good.clean)).trans opEq.symm)
  exact ⟨lex,fresh,cx,state,a,live,recv,rfl,rfl,allocated,rfl,ctxEq,frame⟩

theorem Layout.chain (h : Layout st scope recvArg n lex fresh cx) :
    Chain fresh.val lex.val := by
  rw [h.store,h.path]
  exact h.outer.push h.allocation (envDecl nilV)

theorem Layout.growth (h : Layout st scope recvArg n lex fresh cx) :
    Later st.val fresh.val := by
  rw [h.store]
  exact (env_frame h.allocation (envDecl nilV)).later h.initial

theorem Layout.next (h : Layout st scope recvArg n lex fresh cx) :
    Allocation fresh.val (n + 1) := by
  rw [h.store]
  exact (h.allocation.env_alloc scope.val (envDecl nilV)).2.1

theorem Layout.heap (h : Layout st scope recvArg n lex fresh cx) :
    fresh.val.atN 0 = st.val.atN 0 := by
  rw [h.store]
  exact (h.allocation.env_alloc scope.val (envDecl nilV)).2.2.2.2

theorem Layout.unique (h : Layout st scope recvArg n lex fresh cx)
    {path : Local.Path} {u : St} (candidate : F.sym42 path u = F.lexical_env_alloc_decl_2 st scope) :
    path = lex ∧ u = fresh := by
  have ok := h.frame.record.state
  have seen : op {} "," [path.val,u.val] = pair lex.val fresh.val :=
    (congrArg Subtype.val (candidate.trans h.allocated.symm)).trans
      (node_eq (xs := [lex.val,fresh.val]) r42 (both_ok (h.chain.clean ok) ok.clean))
  obtain ⟨pathEq,uEq⟩ := pair_args (unwrap r42 seen).2
  exact ⟨Subtype.ext pathEq,Subtype.ext uEq⟩

theorem Layout.fields (h : Layout st scope recvArg n lex fresh cx) :
    F.execution_ctx_lexical_env_1 cx = lex ∧ F.execution_ctx_variable_env_1 cx = lex ∧
      F.execution_ctx_this_binding_1 cx = recvArg ∧ F.execution_ctx_strict_1 cx = F.true_0 := by
  have ok := single_ok (h.frame.context.clean h.frame.record.state)
  refine ⟨Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_,Subtype.ext ?_⟩
  · exact (compute_eq (v := cx.val.atN 0) r188 ok rfl).trans (by rw [h.exactContext]; rfl)
  · exact (compute_eq (v := cx.val.atN 1) r191 ok rfl).trans (by rw [h.exactContext]; rfl)
  · exact (compute_eq (v := cx.val.atN 2) r190 ok rfl).trans (by rw [h.exactContext]; rfl)
  · exact (compute_eq (v := cx.val.atN 3) r189 ok rfl).trans (h.frame.strict.trans true_bit.symm)

end JsProof.JSCert.Source.Entering

#print axioms JsProof.JSCert.Source.Entering.openFrame
#print axioms JsProof.JSCert.Source.Entering.Layout.chain
#print axioms JsProof.JSCert.Source.Entering.Layout.growth
#print axioms JsProof.JSCert.Source.Entering.Layout.next
#print axioms JsProof.JSCert.Source.Entering.Layout.heap
#print axioms JsProof.JSCert.Source.Entering.Layout.unique
#print axioms JsProof.JSCert.Source.Entering.Layout.fields
