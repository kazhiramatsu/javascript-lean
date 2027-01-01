import JPreservationFinally
import JExecutionIntro

/-!
Composition of two certified effects in the repaired relation. The
finalizer starts in the body's post-state. Its own updates survive both
normal and abrupt exit, even when the body has already thrown.
-/
namespace JsProof.JSCert.Typed.Invariant.Control
open Concrete Total Window
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c body t r f u q : T}

/-- A finalizing statement has been evaluated already. If it completed
    normally, use the dedicated rule. Otherwise use actual propagation. -/
theorem exit_exists (cfg : Input) (start after : St) (cx : Ctx)
    (prior : E .t_res) (clean : prior.val.ok = true)
    (last : Out) (seen : last.val = done after.val q)
    (hu : StateOK after.val) (hq : Result after.val q) :
    ∃ o, Execution.Derives cfg (.stat start cx (F.stat_try_5_2 prior last) o) := by
  rcases terminal_cases hq with ⟨v,n,rfl⟩ | ⟨_,abrupt⟩
  · let saved : E .t_resvalue := ⟨v,n.typed hu⟩
    have same : last = F.out_ter_2 after saved :=
      Subtype.ext (seen.trans (emit_normal hu n).symm)
    rw [same]
    exact ⟨_,.red_stat_try_5_finally_result _ _ _ _ _⟩
  · let e := F.stat_try_5_2 prior last
    have ok : last.val.ok = true := seen.symm ▸ Outcome.clean (.terminated hu hq)
    have form : e.val = .node "stat_try_5" [prior.val,last.val] :=
      node_eq (k := "stat_try_5") r967 (both_ok clean ok)
    have valid : e.val.ok = true := by rw [form,T.ok]; exact both_ok clean ok
    refine ⟨last,.red_stat_abort start cx e last ?_ ?_ ?_ ?_⟩
    · apply Subtype.ext
      change op {} "out_of_ext_stat" [e.val] = op {} "Some" [last.val]
      rw [node_eq r70 (single_ok ok)]
      apply compute_eq r378 (single_ok valid)
      rw [form]
      rfl
    · change op {} "abort" [last.val] = yes
      apply compute_eq r74 (single_ok ok)
      rw [seen]
      exact abrupt
    · intro intercepted
      change op {} "abort_intercepted_stat" [e.val] = yes at intercepted
      have neg : op {} "abort_intercepted_stat" [e.val] = no := by
        apply compute_eq r78 (single_ok valid)
        rw [form]
        rfl
      rw [neg] at intercepted
      cases intercepted
    · unfold Execution.canPropagate
      rw [form]
      rintro (h | h)
      · exact (by decide : ("stat_try_5" : String) ≠ "stat_try_1") h.1
      · exact (by decide : ("stat_try_5" : String) ≠ "stat_for_5") h.1

theorem protect_source (p : Source .t_stat body) (h : Source .t_stat f) :
    Source .t_stat (protect body f) :=
  .node rfl (.group30 .stat_try_3) r962 (.args p (.args .none (.args (.some h) .noArgs)))

theorem protect_code (body f : Stmt) (p : Source .t_stat body.val) (h : Source .t_stat f.val) :
    (F.stat_try_3 body F.None_0 (F.Some_1 f)).val = protect body.val f.val := by
  change op {} "stat_try" [body.val,op {} "None" [],op {} "Some" [f.val]] = _
  have a : op {} "None" [] = absent := node_eq r69 rfl
  have b : op {} "Some" [f.val] = present f.val := node_eq r70 (single_ok h.clean)
  rw [a,b]
  exact node_eq r962 (three_ok p.clean (Source.clean (Source.none (a := .t_stat)))
    (Source.clean (.some h)))

theorem try_exists (first : Effect cfg s c body t r) (cleanup : Effect cfg t c f u q) :
    Has .t_stat (protect body f) ∧ ∃ o, Runs cfg s c (protect body f) o := by
  let origin : St := ⟨s,first.origin.1⟩
  let cx : Ctx := ⟨c,first.origin.2⟩
  let mid : St := ⟨t,first.typed⟩
  let post : St := ⟨u,cleanup.typed⟩
  let p : Stmt := ⟨body,first.statement⟩
  let k : Stmt := ⟨f,cleanup.statement⟩
  let saved : E .t_res := ⟨r,first.result.typed first.final⟩
  let last := terminal post q cleanup.final cleanup.result
  have run1 : Execution.Derives cfg (.stat origin cx p (F.out_ter_2 mid saved)) := by
    apply Runs.typed
    change Runs cfg s c body (op {} "out_ter" [t,r])
    rw [emit first.final first.result]
    exact first.witness
  have run2 : Execution.Derives cfg (.stat mid cx k last) := Runs.typed cleanup.witness
  obtain ⟨o,exit⟩ := exit_exists cfg mid post cx saved (first.result.clean first.final)
    last (q := q) rfl cleanup.final cleanup.result
  have fin := Execution.Derives.red_stat_try_4_finally mid cx saved k o last run2 exit
  have route : Execution.Derives cfg (.stat origin cx
      (F.stat_try_1_3 (F.out_ter_2 mid saved) F.None_0 (F.Some_1 k)) o) := by
    by_cases h : F.res_type_1 saved = F.restype_throw_0
    · exact .red_stat_try_1_throw_no_catch origin mid cx saved _ _ h fin
    · exact .red_stat_try_1_no_throw origin mid cx saved _ _ _ h fin
  have proof := Execution.Derives.red_stat_try origin cx p F.None_0 (F.Some_1 k) o _ run1 route
  have code := protect_code p k first.source cleanup.source
  exact ⟨code ▸ (F.stat_try_3 p F.None_0 (F.Some_1 k)).property,
    o.val,Runs.adjust proof rfl rfl code rfl⟩

theorem Effect.protect (first : Effect cfg s c body t r) (cleanup : Effect cfg t c f u q) :
    Effect cfg s c (Control.protect body f) u (carry r q) := by
  obtain ⟨typed,out,run⟩ := try_exists first cleanup
  have force : Forces cfg s c (Control.protect body f) (done u (carry r q)) :=
    try_forced first cleanup
  have eq := force run
  exact ⟨first.state,first.context,protect_source first.source cleanup.source,typed,
    cleanup.final,cleanup.typed,first.frame.trans cleanup.frame,
    carry_result first.result cleanup.frame cleanup.result,eq ▸ run,force⟩

end JsProof.JSCert.Typed.Invariant.Control
