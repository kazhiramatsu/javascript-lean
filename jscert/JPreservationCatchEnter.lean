import JPreservationCatchTail
import JPreservationCatchRead

/-!
Inversion of red_stat_try_2_catch. The restored context is used for
the next continuation even when the handler has allocated more records.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {cfg : Input} {s c k v p u q f w r : T} {n : Nat}

theorem enter_forced (h : Ready s c k v n)
    (handler : Effect cfg (written s n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Forces cfg (opened s n) c (.node "stat_try_2"
      [normalOut (written s n k v) emptyRV,chain c n,p,f]) (done w r) := by
  intro out run
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := run
  rcases reveal d code (by decide) with b | step
  · have eq : o.val = normalOut (written s n k v) emptyRV :=
      b.selected (by rw [code]; rfl)
    have enabled : op {} "abort" [o.val] = yes := b.abrupt
    rw [eq,compute_eq (v := no) r74 (single_ok h.output_clean) rfl] at enabled
    cases enabled
  change Clause cfg .stat_try_2 st cx e o at step
  cases step with
  | red_stat_try_2_catch _ _ after lex body fin _ actual runCatch next =>
    change op {} "stat_try_2" [op {} "out_void" [after.val],lex.val,body.val,fin.val] = _ at code
    obtain ⟨result,scope,stmt,ef⟩ := quad (unwrap r964 code).2
    have restored : (F.execution_ctx_with_lex_2 cx lex).val = caughtCtx c n := by
      change op {} "execution_ctx_with_lex" [cx.val,lex.val] = _
      rw [ctx,scope]
      exact h.caught
    have post := handler.force (Runs.adjust runCatch (void_input result) restored stmt rfl)
    apply cleanup.after_catch (s := written s n k v) handler.final
    apply Runs.adjust next (void_input result) ctx _ rfl
    change op {} "stat_try_3" [actual.val,fin.val] = _
    rw [post,ef]
    exact node_eq r965 (both_ok (Outcome.clean (.terminated handler.final handler.result))
      cleanup.source.clean)

def arm (k p : T) := present (pair k p)
def recover (body k p f : T) := T.node "stat_try" [body,arm k p,f]

theorem arm_source (name : Name k) (stmt : Source .t_stat p) :
    Source (.opt (.pair .t_string .t_stat)) (arm k p) :=
  .some (.pair (.text name) stmt)

theorem arm_fields {name body : T} (code : op {} "Some" [op {} "," [name,body]] = arm k p) :
    name = k ∧ body = p :=
  pair_args (unwrap r42 (single_present code)).2

theorem arm_code (name : Name k) (stmt : Source .t_stat p) :
    op {} "Some" [op {} "," [k,p]] = arm k p := by
  rw [node_eq r42 (both_ok name.clean stmt.clean)]
  exact node_eq r70 (single_ok (Source.clean (.pair (.text name) stmt)))

theorem recover_source {body : T} (b : Source .t_stat body)
    (name : Name k) (stmt : Source .t_stat p) (fin : Source (.opt .t_stat) f) :
    Source .t_stat (recover body k p f) :=
  .node rfl (.group30 .stat_try_3) r962 (.args b (.args (arm_source name stmt) (.args fin .noArgs)))

end JsProof.JSCert.Typed.Invariant.Catch
