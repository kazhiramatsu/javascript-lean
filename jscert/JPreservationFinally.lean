import JPreservationEffect

/-!
The two exits of a finally clause in JsInterpreter.v 2197–2206 and
JsPrettyRules.v 722–729. The abort guard is examined before concluding
that the cleanup is abrupt. The saved tree is normalized because out_ter
is a coercion in the concrete implementation.
-/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c body t r f u q raw : T}

theorem exit_forced (ok : raw.ok = true) (prior : normal raw = r)
    (hu : StateOK u) (hq : Result u q) :
    Forces cfg t c (.node "stat_try_5" [raw,done u q]) (done u (carry r q)) := by
  intro out h
  obtain ⟨st,cx,e,o,_,_,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | last
  · have eq : o.val = done u q := b.selected (by rw [code]; rfl)
    have enabled : op {} "abort" [o.val] = yes := b.abrupt
    rw [eq] at enabled
    rw [eq,abort_carries hu hq enabled]
  · change Clause cfg .stat_try_5 st cx e o at last
    cases last with
    | red_stat_try_5_finally_result _ after _ saved value =>
      change op {} "stat_try_5" [saved.val,
        op {} "out_ter" [after.val,op {} "res_normal" [value.val]]] = _ at code
      obtain ⟨mem,finished⟩ := pair_args (unwrap r967 code).2
      obtain ⟨same,n⟩ := normal_stored finished
      change op {} "out_ter" [after.val,saved.val] = _
      rw [mem,same,normalized_emit hu ok,prior,n,carry_normal]

theorem cleanup_forced (cleanup : Effect cfg t c f u q)
    (ok : raw.ok = true) (prior : normal raw = r) :
    Forces cfg t c (.node "stat_try_4" [raw,present f]) (done u (carry r q)) := by
  intro out h
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | last
  · exact False.elim (b.invalid (by rw [code]; rfl))
  · change Clause cfg .stat_try_4 st cx e o at last
    cases last with
    | red_stat_try_4_no_finally _ _ saved =>
      change op {} "stat_try_4" [saved.val,op {} "None" []] = _ at code
      exact False.elim (none_ne_some (pair_args (unwrap r966 code).2).2)
    | red_stat_try_4_finally _ _ saved stmt _ actual runFinal next =>
      change op {} "stat_try_4" [saved.val,op {} "Some" [stmt.val]] = _ at code
      obtain ⟨mem,some⟩ := pair_args (unwrap r966 code).2
      have fin := cleanup.force (Runs.adjust runFinal entry ctx (single_present some) rfl)
      have live := Outcome.clean (.terminated cleanup.final cleanup.result)
      apply exit_forced (t := t) (c := c) (cfg := cfg) ok prior cleanup.final cleanup.result
      apply Runs.adjust next entry ctx _ rfl
      change op {} "stat_try_5" [saved.val,actual.val] = _
      rw [mem,fin]
      exact node_eq r967 (both_ok ok live)

theorem no_catch_forced (cleanup : Effect cfg t c f u q) :
    Forces cfg s c (.node "stat_try_1" [done t r,absent,present f]) (done u (carry r q)) := by
  intro out h
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | beginTry
  · exact False.elim (b.must_visit code)
  · change Clause cfg .stat_try_1 st cx e o at beginTry
    cases beginTry with
    | red_stat_try_1_no_throw _ after _ saved catchPart finalPart _ _ next =>
      change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
        catchPart.val,finalPart.val] = _ at code
      obtain ⟨res,_,handler⟩ := triple (unwrap r963 code).2
      obtain ⟨same,prior,ok⟩ := unroll_done res
      apply cleanup_forced cleanup ok prior
      apply Runs.adjust next same ctx _ rfl
      change op {} "stat_try_4" [saved.val,finalPart.val] = _
      rw [handler]
      exact node_eq r966 (both_ok ok (Source.clean (.some cleanup.source)))
    | red_stat_try_1_throw_no_catch _ after _ saved finalPart _ _ next =>
      change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
        op {} "None" [],finalPart.val] = _ at code
      obtain ⟨res,_,handler⟩ := triple (unwrap r963 code).2
      obtain ⟨same,prior,ok⟩ := unroll_done res
      apply cleanup_forced cleanup ok prior
      apply Runs.adjust next same ctx _ rfl
      change op {} "stat_try_4" [saved.val,finalPart.val] = _
      rw [handler]
      exact node_eq r966 (both_ok ok (Source.clean (.some cleanup.source)))
    | red_stat_try_1_throw_catch _ _ after _ _ _ _ _ _ name saved handler finalPart _ _ _ _ _ _ _ _ _ =>
      change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
        op {} "Some" [(F.sym42 name handler).val],finalPart.val] = _ at code
      exact False.elim (some_ne_none (triple (unwrap r963 code).2).2.1)

def protect (body f : T) := T.node "stat_try" [body,absent,present f]

theorem try_forced (first : Effect cfg s c body t r) (cleanup : Effect cfg t c f u q) :
    Forces cfg s c (protect body f) (done u (carry r q)) := by
  intro out h
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := h
  unfold protect at code
  rcases reveal d code (by decide) with b | proceed
  · exact False.elim (b.invalid (by rw [code]; rfl))
  · change Clause cfg .stat_try st cx e o at proceed
    cases proceed with
    | red_stat_try _ _ stmt handler finalPart _ actual eval next =>
      change op {} "stat_try" [stmt.val,handler.val,finalPart.val] = _ at code
      obtain ⟨main,missing,some⟩ := triple (unwrap r962 code).2
      have prior := first.force (Runs.adjust eval entry ctx main rfl)
      have live := Outcome.clean (.terminated first.final first.result)
      apply no_catch_forced (s := s) cleanup
      apply Runs.adjust next entry ctx _ rfl
      change op {} "stat_try_1" [actual.val,handler.val,finalPart.val] = _
      rw [prior,missing,some]
      exact node_eq r963 (three_ok live (Source.clean (Source.none (a := .t_stat)))
        (Source.clean (.some cleanup.source)))

end JsProof.JSCert.Typed.Invariant.Control
