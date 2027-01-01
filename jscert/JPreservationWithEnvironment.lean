import JPreservationWithReady

/-!
According to JsPrettyRules.v red_stat_with_1, lexical_env_alloc_object
sets provide_this_true. Only the lexical environment changes in the
execution context. Both allocated cells persist in the concrete store.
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

def objectEnv (n : Nat) := envObj (address n) yes
def enteredState (s : T) (n : Nat) := insertEnv (allocated s n) (n+1) (objectEnv n)
def enteredContext (c : T) (n : Nat) := Catch.caughtCtx c (n+1)
def prefixChain (c : T) (n : Nat) := Catch.chain c (n+1)

theorem Prepared.second (h : Prepared s n) : Allocation (allocated s n) (n+1) :=
  h.alloc.object_step shape

theorem Prepared.environment (h : Prepared s n) :
    Environment (allocated s n) (objectEnv n) := .object true h.live

theorem Prepared.entered (h : Prepared s n) : StateOK (enteredState s n) :=
  h.final.insert_environment h.second h.environment

theorem Prepared.preserved (h : Prepared s n) : Extends s (enteredState s n) :=
  (object_frame h.alloc shape).trans (env_frame h.second (objectEnv n))

theorem Prepared.context (h : Prepared s n) (hc : Context s c) :
    Context (enteredState s n) (enteredContext c n) := by
  have step := hc.later h.later
  have frame := (env_frame h.second (objectEnv n)).later h.final
  cases step with
  | @mk lex variables recv strict chain vars suffix value =>
    obtain ⟨prior,eq⟩ := suffix
    exact .mk strict (chain.push h.second _) (vars.later frame) ⟨index (n+1) :: prior,by
      change index (n+1) :: lex.args = (index (n+1) :: prior) ++ variables.args
      rw [eq]; rfl⟩ (value.later frame)

theorem Prepared.recorded (h : Prepared s n) :
    Allocation (enteredState s n) (n+2) ∧ getObj (enteredState s n) (address n) = shape ∧
    getKey ((enteredState s n).atN 1) (index (n+1)) = objectEnv n ∧
    (∀ k, k ≠ address n → getObj (enteredState s n) k = getObj s k) ∧
    (∀ k, k ≠ index (n+1) → getKey ((enteredState s n).atN 1) k = getKey (s.atN 1) k) := by
  have obj := h.alloc.object_alloc shape
  obtain ⟨_,last,env,other,table⟩ := h.second.env_alloc nilV (objectEnv n)
  refine ⟨last,?_,env,?_,?_⟩
  · unfold getObj
    rw [enteredState,table]
    exact h.read
  · intro k ne
    unfold getObj
    rw [enteredState,table]
    exact obj.2.2.2.1 k ne
  · intro k ne
    rw [enteredState,other _ ne,allocated,obj.2.2.2.2]

theorem provide : F.provide_this_true_0.val = yes := compute_eq (xs := []) r451 rfl rfl

theorem Prepared.lex (h : Prepared s n) (hc : Context s c) :
    op {} "execution_ctx_lexical_env" [c] = c.atN 0 :=
  compute_eq r188 (single_ok (hc.clean h.state)) rfl

theorem Prepared.allocate_env (h : Prepared s n) (hc : Context s c) :
    op {} "lexical_env_alloc_object" [allocated s n,c.atN 0,address n,yes] =
      pair (prefixChain c n) (enteredState s n) :=
  (compute_eq (v := allocEnv (allocated s n) (c.atN 0) (objectEnv n)) r307
    (Catch.four_ok h.final.clean ((Catch.lexical hc).clean h.state)
      h.value.clean (Branch.boolean_clean true)) rfl).trans
      (h.second.env_alloc (c.atN 0) (objectEnv n)).1

theorem Prepared.context_eq (h : Prepared s n) (hc : Context s c) :
    op {} "execution_ctx_with_lex" [c,prefixChain c n] = enteredContext c n :=
  compute_eq r192 (both_ok (hc.clean h.state) (Catch.chain_clean h.state hc _)) rfl

theorem Prepared.typed_pair (h : Prepared st.val n) (hc : Context st.val cx.val) :
    Has (.pair (.seq .t_env_loc) .t_state)
      (pair (prefixChain cx.val n) (enteredState st.val n)) :=
  has_op (.group4 .lexical_env_alloc_object_4)
    (.cons h.store.property (.cons
      (has_op (.group3 .execution_ctx_lexical_env_1) (.cons cx.property .nil) (h.lex hc))
      (.cons (pointer n).property (.cons (provide ▸ F.provide_this_true_0.property) .nil))))
    (h.allocate_env hc)

theorem Prepared.typed_ctx (h : Prepared st.val n) (hc : Context st.val cx.val) :
    Has .t_execution_ctx (enteredContext cx.val n) :=
  has_op (.group3 .execution_ctx_with_lex_2)
    (.cons cx.property (.cons (.first (h.typed_pair hc)) .nil)) (h.context_eq hc)

end JsProof.JSCert.Typed.Invariant.WithStmt
