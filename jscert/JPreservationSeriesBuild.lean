import JPreservationSeriesMerge

/-! Building actual derivations of the two program continuations. The
    abrupt branch requires only the source and typing of the next item. -/
namespace JsProof.JSCert.Typed.Invariant.Script.Series
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op


variable {cfg : Input} {st : St} {cx : Ctx} {e : ExtProg} {out : Out} {strict : Bool}
  {xs ys : List T} {p s c v t r u q : T}


theorem bypass (cfg : Input) (st : St) (cx : Ctx) {prior : Out} {stmt : Stmt}
    (state : StateOK t) (complete : Result t r) (observed : prior.val = done t r)
    (abrupt : Abrupt r) (source : Source .t_stat stmt.val) :
    Execution.Derives cfg (.prog st cx (F.prog_1_2 prior (F.element_stat_1 stmt)) prior) := by
  let step := F.prog_1_2 prior (F.element_stat_1 stmt)
  have clean : prior.val.ok = true := observed.symm ▸ Outcome.clean (.terminated state complete)
  have args := both_ok clean (elem_source source).clean
  have code : step.val = .node "prog_1" [prior.val,element stmt.val] := by
    change op {} "prog_1" [prior.val,(F.element_stat_1 stmt).val] = _
    rw [singleton_item source]
    exact node_eq r442 args
  have ok : step.val.ok = true := by rw [code,T.ok]; exact args
  apply Execution.Derives.red_prog_abort
  · apply Subtype.ext
    change op {} "out_of_ext_prog" [step.val] = op {} "Some" [prior.val]
    rw [node_eq r70 (single_ok clean),compute_eq (v := outAt step.val) r376 (single_ok ok) rfl,
      code]
    rfl
  · change op {} "abort" [prior.val] = yes
    rw [observed]
    exact abort_enabled state complete abrupt
  · intro test
    change op {} "abort_intercepted_prog" [step.val] = yes at test
    rw [compute_eq (v := flag (caught step.val)) r76 (single_ok ok) rfl,code] at test
    have none : caught (.node "prog_1" [prior.val,element stmt.val]) = false := rfl
    rw [none] at test
    cases test

theorem enables (start mid : St) {stmt : Stmt} {prior : Out}
    (last : Last cfg mid.val cx.val r stmt.val u q) (state : StateOK mid.val)
    (complete : Result mid.val r) (before : prior.val = done mid.val r) :
    ∃ out, Execution.Derives cfg (.prog start cx (F.prog_1_2 prior (F.element_stat_1 stmt)) out) := by
  cases last with
  | skip abrupt src _ => exact ⟨_,bypass cfg start cx state complete before abrupt src⟩
  | @evaluate value _ _ latest saved eff =>
    let slot : E .t_resvalue := ⟨value,saved.normal.typed state⟩
    have equals : prior = F.out_ter_2 mid slot :=
      Subtype.ext (before.trans (emit_normal state saved.normal).symm)
    let post : St := ⟨u,eff.typed⟩
    let record : E .t_res := ⟨latest,eff.result.typed eff.final⟩
    have active : Execution.Derives cfg (.stat mid cx stmt (F.out_ter_2 post record)) :=
      (eff.iff_derives _).mpr (emit eff.final eff.result)
    rw [equals]
    exact ⟨_,.red_prog_1_stat start mid cx stmt slot _ _ active
      (.red_prog_2 mid post cx record _ slot rfl)⟩

theorem combine {stmt : Stmt} {prior : Out} (front : Entries xs)
    (source : Source .t_stat stmt.val)
    (first : Execution.Derives cfg (.prog st cx (front.script strict) prior))
    (next : Execution.Derives cfg (.prog st cx (F.prog_1_2 prior (F.element_stat_1 stmt)) out)) :
    Execution.Derives cfg (.prog st cx ((front.push source stmt.property).script strict) out) := by
  have same : (front.push source stmt.property).list =
      F.sym38 front.list (F.element_stat_1 stmt) := Subtype.ext (append_code front source).symm
  unfold Entries.script
  rw [same]
  exact .red_prog_cons st cx (Branch.bit strict) (F.element_stat_1 stmt) front.list prior out first next

end JsProof.JSCert.Typed.Invariant.Script.Series
