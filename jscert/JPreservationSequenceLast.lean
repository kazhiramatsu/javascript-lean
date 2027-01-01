import JPreservationSequenceAbort

/-!
The two block continuations. The second one handles every terminating
completion, including throws. The first one evaluates the next statement
only when the previous completion was normal.
-/
namespace JsProof.JSCert.Typed.Invariant.Sequence
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s t c r v p u q : T}

theorem last_forced (state : StateOK u) (old : Saved u v) (latest : Result u q) :
    Forces cfg t c (.node "stat_block_2" [v,done u q]) (done u (fill v q)) := by
  intro out h
  obtain ⟨st,cx,e,o,_,_,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | step
  · exact False.elim (intercepted b (by rw [code]; rfl))
  change Clause cfg .stat_block_2 st cx e o at step
  cases step with
  | red_stat_block_2_throw _ after _ res saved thrown =>
    change op {} "stat_block_2" [saved.val,op {} "out_ter" [after.val,res.val]] = _ at code
    have delivered := (pair_args (unwrap r906 code).2).2
    have eq := (read_result (v := res) delivered).2
    have guard := congrArg Subtype.val thrown
    change op {} "res_type" [res.val] = F.restype_throw_0.val at guard
    rw [eq,compute_eq (v := q.atN 0) r476 (single_ok (latest.clean state)) rfl] at guard
    have flag : F.restype_throw_0.val = atom "restype_throw" :=
      node_eq (k := "restype_throw") (xs := []) r481 rfl
    rw [if_throw latest (congrArg T.tag (guard.trans flag))]
    exact delivered
  | red_stat_block_2_not_throw _ after _ res updated saved _ write =>
    change op {} "stat_block_2" [saved.val,op {} "out_ter" [after.val,res.val]] = _ at code
    obtain ⟨mem,delivered⟩ := pair_args (unwrap r906 code).2
    obtain ⟨same,eq⟩ := read_result (v := res) delivered
    have value := congrArg Subtype.val write
    change updated.val = op {} "res_overwrite_value_if_empty" [saved.val,res.val] at value
    change op {} "out_ter" [after.val,updated.val] = _
    rw [value,same,mem,eq,overwrite (old.normal.clean state) (latest.clean state)]
    exact emit state (preserve old latest)

theorem continue_forced (old : Saved t v) (next : Effect cfg t c p u q) :
    Forces cfg s c (.node "stat_block_1" [normalOut t v,p]) (done u (fill v q)) := by
  intro out h
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | step
  · exact False.elim (cannot_skip b (by rw [code]; rfl) next.state old.normal)
  change Clause cfg .stat_block_1 st cx e o at step
  cases step with
  | red_stat_block_1 _ after _ stmt val _ actual eval last =>
    change op {} "stat_block_1"
      [op {} "out_ter" [after.val,op {} "res_normal" [val.val]],stmt.val] = _ at code
    obtain ⟨prior,ep⟩ := pair_args (unwrap r905 code).2
    obtain ⟨same,mem⟩ := Shape.read_slot val.property old.normal next.state prior
    have result := next.force (Runs.adjust eval same ctx ep rfl)
    apply last_forced (t := t) (c := c) next.final (old.later next.frame) next.result
    apply Runs.adjust last same ctx _ rfl
    change op {} "stat_block_2" [val.val,actual.val] = _
    rw [mem,result]
    exact node_eq r906 (both_ok (old.normal.clean next.state)
      (Outcome.clean (.terminated next.final next.result)))

theorem merge_exists (cfg : Input) (prior after : St) (cx : Ctx)
    (res : E .t_res) (saved : E .t_resvalue) :
    ∃ o, Execution.Derives cfg
      (.stat prior cx (F.stat_block_2_2 saved (F.out_ter_2 after res)) o) := by
  by_cases thrown : F.res_type_1 res = F.restype_throw_0
  · exact ⟨_,.red_stat_block_2_throw _ _ _ _ _ thrown⟩
  · exact ⟨_,.red_stat_block_2_not_throw _ _ _ _ _ _ thrown rfl⟩

end JsProof.JSCert.Typed.Invariant.Sequence
