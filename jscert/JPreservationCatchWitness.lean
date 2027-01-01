import JPreservationCatchForce

/-!
Actual executions of the catch continuations. The same fresh location
is used for allocation, the two writes and the handler context.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


abbrev Lex := E (.seq .t_env_loc)
abbrev Opt := E (.opt .t_stat)
variable {cfg : Input} {s c k v t p u q f w r : T} {n : Nat} {cx : Ctx}

def pushed (c : Ctx) (n : Nat) : Lex :=
  F.sym47 (address n) (F.execution_ctx_lexical_env_1 c)

theorem pushed_eq (h : Ready t cx.val k v n) :
    (pushed cx n).val = chain cx.val n := by
  change op {} "::" [index n,op {} "execution_ctx_lexical_env" [cx.val]] = _
  rw [h.lex]
  exact scope_lex h

theorem caught_eq (h : Ready t cx.val k v n) :
    (F.execution_ctx_with_lex_2 cx (pushed cx n)).val = caughtCtx cx.val n := by
  change op {} "execution_ctx_with_lex" [cx.val,(pushed cx n).val] = _
  rw [pushed_eq h]
  exact h.caught

theorem enter_exists (h : Ready t cx.val k v n) (typed : Has .t_state (opened t n))
    (body : Stmt) (handler : Effect cfg (written t n k v) (caughtCtx cx.val n) body.val u q)
    (cleanup : Tail cfg u cx.val q f w r) :
    ∃ (fin : Opt) (o : Out), fin.val = f ∧
      Execution.Derives cfg (.stat (openStore typed) cx
        (F.stat_try_2_4 (F.out_void_1 (finalStore h typed)) (pushed cx n) body fin) o) := by
  let after : St := ⟨u,handler.typed⟩
  let prior : E .t_res := ⟨q,handler.result.typed handler.final⟩
  obtain ⟨fin,out,eq,runFinal⟩ := Tail.admits (st := after) (cx := cx) (prior := prior)
    cleanup (handler.result.clean handler.final)
  have runCatch : Execution.Derives cfg (.stat (finalStore h typed)
      (F.execution_ctx_with_lex_2 cx (pushed cx n)) body (F.out_ter_2 after prior)) := by
    apply Runs.typed
    change Runs cfg (written t n k v)
      (F.execution_ctx_with_lex_2 cx (pushed cx n)).val body.val (op {} "out_ter" [u,q])
    rw [caught_eq h,emit handler.final handler.result]
    exact handler.witness
  exact ⟨fin,out,eq,.red_stat_try_2_catch _ _ _ _ _ _ _ _ runCatch
    (.red_stat_try_3_catch_result _ _ _ _ _ _ runFinal)⟩

theorem thrown_exists (entry after : St) (h : Ready after.val cx.val k v n)
    (saved : E .t_res) (raised : saved.val = result "throw" v)
    (body : Stmt) (handler : Effect cfg (written after.val n k v) (caughtCtx cx.val n) body.val u q)
    (cleanup : Tail cfg u cx.val q f w r) :
    ∃ (fin : Opt) (o : Out), fin.val = f ∧
      Execution.Derives cfg (.stat entry cx
        (F.stat_try_1_3 (F.out_ter_2 after saved) (F.Some_1 (F.sym42 (keyOf h) body)) fin) o) := by
  have typed : Has .t_state (opened after.val n) := .second (h.has_scope after.property cx.property)
  obtain ⟨fin,o,eq,next⟩ := enter_exists h typed body handler cleanup
  have kind : F.res_type_1 saved = F.restype_throw_0 := by
    apply Subtype.ext
    change op {} "res_type" [saved.val] = _
    rw [raised]
    exact throw_type h.state h.value
  have same : F.sym42 (pushed cx n) (openStore typed) =
      F.lexical_env_alloc_decl_2 after (F.execution_ctx_lexical_env_1 cx) := by
    apply Subtype.ext
    change op {} "," [(pushed cx n).val,opened after.val n] =
      op {} "lexical_env_alloc_decl" [after.val,op {} "execution_ctx_lexical_env" [cx.val]]
    rw [pushed_eq h,h.lex]
    exact scope_pair h
  have payload : F.res_value_1 saved = F.resvalue_value_1 (valueOf h) := by
    apply Subtype.ext
    change op {} "res_value" [saved.val] = op {} "resvalue_value" [v]
    rw [raised,throw_value h.state h.value,compute_eq (v := asVal v) r485
      (single_ok h.value.clean) rfl,Value_asVal h.value]
  exact ⟨fin,o,eq,.red_stat_try_1_throw_catch (valueOf h) entry after (openStore typed) cx
    (F.execution_ctx_lexical_env_1 cx) (pushed cx n) (F.execution_ctx_lexical_env_1 cx)
    (address n) (keyOf h) saved body fin _ o kind rfl same rfl payload
    ((bind_pair h typed).execution cfg) next⟩

end JsProof.JSCert.Typed.Invariant.Catch
