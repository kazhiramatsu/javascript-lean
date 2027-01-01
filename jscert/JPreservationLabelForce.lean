import JPreservationLabel

/-! Inversion of both the label statement and its continuation. -/
namespace JsProof.JSCert.Typed.Invariant.Labeled
open Concrete Total Window Control Sequence
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s t c l r k p : T}

theorem continue_forced (state : StateOK t) (complete : Result t r) :
    Forces cfg s c (.node "stat_label_1" [l,done t r]) (done t (consume l r)) := by
  intro out h
  obtain ⟨st,cx,e,o,_,_,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | step
  · have same : o.val = done t r := b.selected (by rw [code]; rfl)
    cases matchHit : hit l r with
    | false => rw [if_miss matchHit]; exact same
    | true => exact False.elim (intercepted b (by rw [code,intercept,matchHit]))
  change Clause cfg .stat_label_1 st cx e o at step
  cases step with
  | red_stat_label_1_normal _ after label _ record guard =>
    change op {} "stat_label_1" [label.val,op {} "out_ter" [after.val,record.val]] = _ at code
    have output := (pair_args (unwrap r935 code).2).2
    have same := (read_result (v := record) output).2
    have tag := congrArg Subtype.val guard
    change op {} "res_type" [record.val] = F.restype_normal_0.val at tag
    rw [normal_type,same,compute_eq (v := r.atN 0) r476 (single_ok (complete.clean state)) rfl] at tag
    have miss : hit l r = false := by
      unfold hit
      rw [tag]
      rfl
    rw [if_miss miss]
    exact output
  | red_stat_label_1_break_eq _ after _ record value label guard =>
    change op {} "stat_label_1" [label.val,op {} "out_ter" [after.val,record.val]] = _ at code
    obtain ⟨name,output⟩ := pair_args (unwrap r935 code).2
    obtain ⟨post,recordEq⟩ := read_result (v := record) output
    have full := congrArg Subtype.val guard
    change record.val = op {} "res_intro" [F.restype_break_0.val,value.val,label.val] at full
    rw [name,recordEq] at full
    obtain ⟨payload,clean⟩ := decode_break full.symm (complete.clean state)
    change op {} "out_ter" [after.val,op {} "res_normal" [value.val]] = _
    have target := preserved (l := l) complete
    rw [payload,matched] at target
    rw [payload,matched,post,compute_eq (v := result "normal" value.val) r472 (single_ok clean) rfl]
    exact emit state target

theorem label_forced (key : Name k) (child : Effect cfg s c p t r) :
    Forces cfg s c (wrap k p) (done t (consume (named k) r)) := by
  intro out h
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := h
  unfold wrap at code
  rcases reveal d code (by decide) with b | step
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Clause cfg .stat_label st cx e o at step
  cases step with
  | red_stat_label _ _ name stmt actual _ run next =>
    change op {} "stat_label" [name.val,stmt.val] = _ at code
    obtain ⟨ek,ep⟩ := pair_args (unwrap r934 code).2
    have doneChild := child.force (Runs.adjust run entry ctx ep rfl)
    apply continue_forced (s := s) (c := c) child.final child.result
    apply Runs.adjust next entry ctx _ rfl
    change op {} "stat_label_1" [op {} "label_string" [name.val],actual.val] = _
    rw [ek,named_code key,doneChild]
    exact node_eq r935 (both_ok (named_label key).clean
      (Outcome.clean (.terminated child.final child.result)))

end JsProof.JSCert.Typed.Invariant.Labeled
