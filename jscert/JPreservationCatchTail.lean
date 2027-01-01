import JPreservationBindExists
import JPreservationCompose

/-!
An optional finalizer after a catch. It always sees the restored
execution context and the post-state of the catch. The no-finalizer
case preserves the catch completion as it stands.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


inductive Tail (cfg : Input) (u c q : T) : T → T → T → Prop where
  | skip : Tail cfg u c q absent u q
  | cleanup {f w r} : Effect cfg u c f w r → Tail cfg u c q (present f) w (carry q r)

variable {cfg : Input} {s c u q w r raw f : T}

theorem Tail.source (h : Tail cfg u c q f w r) : Source (.opt .t_stat) f := by
  cases h with
  | skip => exact .none
  | cleanup fin => exact .some fin.source

theorem Tail.closed (h : Tail cfg u c q f w r) (state : StateOK u) (typed : Has .t_state u)
    (complete : Result u q) : StateOK w ∧ Has .t_state w ∧ Later u w ∧ Result w r := by
  cases h with
  | skip => exact ⟨state,typed,.refl _,complete⟩
  | cleanup fin =>
    exact ⟨fin.final,fin.typed,fin.frame,carry_result complete fin.frame fin.result⟩

theorem Tail.forced (h : Tail cfg u c q f w r) (state : StateOK u)
    (ok : raw.ok = true) (saved : normal raw = q) :
    Forces cfg u c (.node "stat_try_4" [raw,f]) (done w r) := by
  cases h with
  | cleanup fin => exact cleanup_forced fin ok saved
  | skip =>
    intro out run
    obtain ⟨st,cx,e,o,entry,_,code,rfl,d⟩ := run
    rcases reveal d code (by decide) with b | last
    · exact False.elim (b.invalid (by rw [code]; rfl))
    change Clause cfg .stat_try_4 st cx e o at last
    cases last with
    | red_stat_try_4_no_finally _ _ prior =>
      change op {} "stat_try_4" [prior.val,op {} "None" []] = _ at code
      have eq := (pair_args (unwrap r966 code).2).1
      change op {} "out_ter" [st.val,prior.val] = _
      rw [entry,eq,normalized_emit state ok,saved]
    | red_stat_try_4_finally _ _ prior stmt _ _ _ _ =>
      change op {} "stat_try_4" [prior.val,op {} "Some" [stmt.val]] = _ at code
      exact False.elim (some_ne_none (pair_args (unwrap r966 code).2).2)

theorem Tail.admits {st : St} {cx : Ctx} {prior : E .t_res}
    (h : Tail cfg st.val cx.val prior.val f w r) (clean : prior.val.ok = true) :
    ∃ (opt : E (.opt .t_stat)) (out : Out), opt.val = f ∧
      Execution.Derives cfg (.stat st cx (F.stat_try_4_2 prior opt) out) := by
  cases h with
  | skip => exact ⟨F.None_0,_,none_eq,.red_stat_try_4_no_finally _ _ _⟩
  | @cleanup body _ result fin =>
    let finalState : St := ⟨w,fin.typed⟩
    let code : Stmt := ⟨body,fin.statement⟩
    let last := terminal finalState result fin.final fin.result
    have run : Execution.Derives cfg (.stat st cx code last) := Runs.typed fin.witness
    obtain ⟨out,exit⟩ := exit_exists cfg st finalState cx prior clean last
      (q := result) rfl fin.final fin.result
    refine ⟨F.Some_1 code,out,?_,.red_stat_try_4_finally _ _ _ _ _ _ run exit⟩
    exact node_eq (k := "Some") r70 (single_ok fin.source.clean)

/-- Automatic abort propagation cannot skip the finalizer after catch. -/
theorem result_intercepted {e : Ext} {o : Out}
    (form : e.val = .node "stat_try_3" [done u q,f])
    (b : Bypass e o) : False := by
  have ok : e.val.ok = true := by
    have eq := congrArg Subtype.val b.identifies
    have outOk := single_arg (k := "abort") (v := o.val) (by
      rw [show op {} "abort" [o.val] = yes from b.abrupt]
      exact Primitive.clean (.boolean true))
    change op {} "out_of_ext_stat" [e.val] = op {} "Some" [o.val] at eq
    rw [node_eq r70 (single_ok outOk)] at eq
    simpa using node_inputs eq
  apply b.free
  change op {} "abort_intercepted_stat" [e.val] = yes
  apply compute_eq r78 (single_ok ok)
  rw [form]
  rfl

theorem Tail.after_catch (h : Tail cfg u c q f w r) (state : StateOK u) :
    Forces cfg s c (.node "stat_try_3" [done u q,f]) (done w r) := by
  intro out run
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := run
  rcases reveal d code (by decide) with b | last
  · exact False.elim (result_intercepted code b)
  change Clause cfg .stat_try_3 st cx e o at last
  cases last with
  | red_stat_try_3_catch_result _ after _ saved fin _ next =>
    change op {} "stat_try_3"
      [op {} "out_ter" [after.val,saved.val],fin.val] = _ at code
    obtain ⟨completed,ef⟩ := pair_args (unwrap r965 code).2
    obtain ⟨same,prior,ok⟩ := unroll_done completed
    apply h.forced state ok prior
    apply Runs.adjust next same ctx _ rfl
    change op {} "stat_try_4" [saved.val,fin.val] = _
    rw [ef]
    exact node_eq r966 (both_ok ok h.source.clean)

end JsProof.JSCert.Typed.Invariant.Catch
