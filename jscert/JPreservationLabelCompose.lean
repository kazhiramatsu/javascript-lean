import JPreservationLabelForce

/-! Construct all three alternatives of label execution. -/
namespace JsProof.JSCert.Typed.Invariant.Labeled
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c t r k p : T}

theorem continue_exists (cfg : Input) (st after : St) (cx : Ctx)
    (label : E .t_label) (saved : E .t_res)
    (name : Label label.val) (state : StateOK after.val) (complete : Result after.val saved.val) :
    ∃ o, Execution.Derives cfg
      (.stat st cx (F.stat_label_1_2 label (F.out_ter_2 after saved)) o) := by
  cases matchHit : hit label.val saved.val with
  | true =>
    obtain ⟨x,memory,eq⟩ := selected complete matchHit
    let value : E .t_resvalue := ⟨x,memory.normal.typed state⟩
    have raised : saved = F.res_intro_3 F.restype_break_0 value label :=
      Subtype.ext (eq.trans (break_result (memory.normal.clean state) name.clean).symm)
    exact ⟨_,.red_stat_label_1_break_eq _ _ _ _ _ _ raised⟩
  | false =>
    rcases terminal_cases complete with ⟨v,_,eq⟩ | ⟨abrupt,_⟩
    · have normal : F.res_type_1 saved = F.restype_normal_0 := by
        apply Subtype.ext
        change op {} "res_type" [saved.val] = _
        rw [normal_type,compute_eq (v := saved.val.atN 0) r476
          (single_ok (complete.clean state)) rfl,eq]
        rfl
      exact ⟨_,.red_stat_label_1_normal _ _ _ _ _ normal⟩
    · let out := F.out_ter_2 after saved
      let step := F.stat_label_1_2 label out
      have raw : out.val = done after.val saved.val := emit state complete
      have ok : out.val.ok = true := raw.symm ▸ Outcome.clean (.terminated state complete)
      have code : step.val = .node "stat_label_1" [label.val,out.val] :=
        node_eq (k := "stat_label_1") r935 (both_ok name.clean ok)
      have clean : step.val.ok = true := by rw [code,T.ok]; exact both_ok name.clean ok
      refine ⟨out,propagate cfg st cx clean state complete raw abrupt ?_ ?_ ?_⟩
      · rw [code]
        rfl
      · rw [code,raw,intercept,matchHit]
      · rw [code]
        exact (by decide : "stat_label_1" ≠ "stat_try_1" ∧ "stat_label_1" ≠ "stat_for_5")

theorem label_exists (key : Name k) (child : Effect cfg s c p t r) :
    Has .t_stat (wrap k p) ∧ ∃ o, Runs cfg s c (wrap k p) o := by
  let st : St := ⟨s,child.origin.1⟩
  let cx : Ctx := ⟨c,child.origin.2⟩
  let after : St := ⟨t,child.typed⟩
  let saved : E .t_res := ⟨r,child.result.typed child.final⟩
  let name : E .t_string := ⟨k,key.typed⟩
  let stmt : Stmt := ⟨p,child.statement⟩
  have proceed : Execution.Derives cfg (.stat st cx stmt (F.out_ter_2 after saved)) := by
    apply Runs.typed
    change Runs cfg s c p (op {} "out_ter" [t,r])
    rw [emit child.final child.result]
    exact child.witness
  have label : Label (F.label_string_1 name).val := by
    change Label (op {} "label_string" [k])
    rw [named_code key]
    exact named_label key
  obtain ⟨o,step⟩ := continue_exists cfg st after cx (F.label_string_1 name)
    saved label child.final child.result
  have proof := Execution.Derives.red_stat_label st cx name stmt _ _ proceed step
  have code : (F.stat_label_2 name stmt).val = wrap k p := wrap_code key child.source
  exact ⟨code ▸ (F.stat_label_2 name stmt).property,o.val,Runs.adjust proof rfl rfl code rfl⟩

theorem label (key : Name k) (child : Effect cfg s c p t r) :
    Effect cfg s c (wrap k p) t (consume (named k) r) := by
  obtain ⟨typed,out,witness⟩ := label_exists key child
  have forced : Forces cfg s c (wrap k p) (done t (consume (named k) r)) :=
    label_forced key child
  exact ⟨child.state,child.context,wrap_source key child.source,typed,child.final,child.typed,
    child.frame,preserved child.result,(forced witness) ▸ witness,forced⟩

end JsProof.JSCert.Typed.Invariant.Labeled
