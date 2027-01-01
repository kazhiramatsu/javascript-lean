import JPreservationCatchEnter

/-!
Every derivation on a thrown completion goes through binding creation
and the actual catch statement. Try does not consume the pre-body store
where the semantics requires the post-body store.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {cfg : Input} {s c k v body t p u q f w r : T} {n : Nat}

theorem thrown_forced (bridge : Projects (Execution.Derives cfg))
    (h : Ready t c k v n) (valid : Canonical v)
    (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Forces cfg s c (.node "stat_try_1" [done t (result "throw" v),arm k p,f]) (done w r) := by
  intro out run
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := run
  rcases reveal d code (by decide) with b | beginTry
  · exact False.elim (b.must_visit code)
  change Clause cfg .stat_try_1 st cx e o at beginTry
  cases beginTry with
  | red_stat_try_1_no_throw _ after _ saved armPart fin _ test _ =>
    change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
      armPart.val,fin.val] = _ at code
    have result := (triple (unwrap r963 code).2).1
    have eq := raw_throw (unroll_done result).2.1
    apply False.elim
    apply test
    apply Subtype.ext
    change op {} "res_type" [saved.val] = _
    rw [eq]
    exact throw_type h.state h.value
  | red_stat_try_1_throw_no_catch _ after _ saved fin _ _ _ =>
    change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
      op {} "None" [],fin.val] = _ at code
    exact False.elim (none_ne_some (triple (unwrap r963 code).2).2.1)
  | red_stat_try_1_throw_catch payload _ after fresh _ old lex tail address name saved
      branch fin initialized _ _ getLex allocated pushed thrown init next =>
    change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
      op {} "Some" [op {} "," [name.val,branch.val]],fin.val] = _ at code
    obtain ⟨complete,clause,ef⟩ := triple (unwrap r963 code).2
    obtain ⟨ek,ep⟩ := arm_fields clause
    obtain ⟨same,prior,_⟩ := unroll_done complete
    have lexEq := congrArg Subtype.val getLex
    change old.val = op {} "execution_ctx_lexical_env" [cx.val] at lexEq
    rw [ctx] at lexEq
    have alloc := congrArg Subtype.val allocated
    change op {} "," [lex.val,fresh.val] = op {} "lexical_env_alloc_decl"
      [after.val,old.val] at alloc
    rw [same] at alloc
    have scope := read_scope (head := address.val) (tail := tail.val)
      h lexEq alloc (congrArg Subtype.val pushed)
    have get := congrArg Subtype.val thrown
    change op {} "res_value" [saved.val] = op {} "resvalue_value" [payload.val] at get
    rw [raw_throw prior] at get
    have value := read_value h.state h.value valid payload get
    have bound := requested h (bridge.trace init) scope.1 ctx
      (request_code h address name payload scope.2.2 ek value)
    apply enter_forced h handler cleanup
    apply Runs.adjust next scope.1 ctx _ rfl
    change op {} "stat_try_2" [initialized.val,lex.val,branch.val,fin.val] = _
    rw [bound,scope.2.1,ep,ef]
    exact node_eq r964 (four_ok h.output_clean (chain_clean h.state h.context n)
      handler.source.clean cleanup.source.clean)

theorem recover_forced (bridge : Projects (Execution.Derives cfg))
    (first : Effect cfg s c body t (result "throw" v)) (h : Ready t c k v n)
    (valid : Canonical v) (handler : Effect cfg (written t n k v) (caughtCtx c n) p u q)
    (cleanup : Tail cfg u c q f w r) :
    Forces cfg s c (recover body k p f) (done w r) := by
  intro out run
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := run
  unfold recover at code
  rcases reveal d code (by decide) with b | step
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Clause cfg .stat_try st cx e o at step
  cases step with
  | red_stat_try _ _ stmt clause fin _ actual runBody next =>
    change op {} "stat_try" [stmt.val,clause.val,fin.val] = _ at code
    obtain ⟨program,ec,ef⟩ := triple (unwrap r962 code).2
    have prior := first.force (Runs.adjust runBody entry ctx program rfl)
    apply thrown_forced (s := s) bridge h valid handler cleanup
    apply Runs.adjust next entry ctx _ rfl
    change op {} "stat_try_1" [actual.val,clause.val,fin.val] = _
    rw [prior,ec,ef]
    exact node_eq r963 (three_ok (Outcome.clean (.terminated first.final first.result))
      (arm_source h.key handler.source).clean cleanup.source.clean)

end JsProof.JSCert.Typed.Invariant.Catch
