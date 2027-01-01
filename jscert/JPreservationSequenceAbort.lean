import JPreservationSequence

/-!
Shared propagation facts for the repaired Execution relation. A child
completion is propagated only if its actual slot is selected, is abrupt,
is not intercepted and satisfies canPropagate.
-/
namespace JsProof.JSCert.Typed.Invariant.Sequence
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s t c r v p : T} {e : Ext} {o : Out}

theorem clean_bypass (b : Bypass e o) : e.val.ok = true := by
  have guard := congrArg Subtype.val b.identifies
  have ok := single_arg (k := "abort") (v := o.val) (by
    rw [show op {} "abort" [o.val] = yes from b.abrupt]
    exact Primitive.clean (.boolean true))
  change op {} "out_of_ext_stat" [e.val] = op {} "Some" [o.val] at guard
  rw [node_eq r70 (single_ok ok)] at guard
  simpa using node_inputs guard

theorem intercepted (b : Bypass e o) (hit : caught e.val = true) : False := by
  apply b.free
  change op {} "abort_intercepted_stat" [e.val] = yes
  rw [compute_eq (v := flag (caught e.val)) r78 (single_ok (clean_bypass b)) rfl,hit]
  rfl

theorem cannot_skip (b : Bypass e o) (seen : outAt e.val = present (normalOut t v))
    (state : StateOK t) (n : Normal t v) : False := by
  have h : op {} "abort" [o.val] = yes := b.abrupt
  have ok : (normalOut t v).ok = true := Outcome.clean (.terminated state (.normal n))
  rw [b.selected seen,compute_eq (v := no) r74 (single_ok ok) rfl] at h
  cases h

theorem propagate (cfg : Input) (st : St) (cx : Ctx)
    (ok : e.val.ok = true) (state : StateOK t) (result : Result t r)
    (out : o.val = done t r) (abrupt : Abrupt r) (identifies : outAt e.val = present o.val)
    (free : caught e.val = false)
    (allowed : e.val.tag ≠ "stat_try_1" ∧ e.val.tag ≠ "stat_for_5") :
    Execution.Derives cfg (.stat st cx e o) := by
  have clean : o.val.ok = true := out.symm ▸ Outcome.clean (.terminated state result)
  apply Execution.Derives.red_stat_abort
  · apply Subtype.ext
    change op {} "out_of_ext_stat" [e.val] = op {} "Some" [o.val]
    rw [node_eq r70 (single_ok clean),compute_eq (v := outAt e.val) r378 (single_ok ok) rfl]
    exact identifies
  · change op {} "abort" [o.val] = yes
    rw [out]
    exact abort_enabled state result abrupt
  · intro test
    change op {} "abort_intercepted_stat" [e.val] = yes at test
    rw [compute_eq (v := flag (caught e.val)) r78 (single_ok ok) rfl,free] at test
    cases test
  · exact fun test => test.elim (fun h => allowed.1 h.1) (fun h => allowed.2 h.1)

theorem read_result {v : E .t_res} (h : op {} "out_ter" [s,v.val] = done t r) :
    s = t ∧ v.val = r := by
  obtain ⟨same,res,ok⟩ := unroll_done h
  exact ⟨same,(Shape.result_stable v.property ok).symm.trans res⟩

theorem bypass_rest (abrupt : Abrupt r) :
    Forces cfg s c (.node "stat_block_1" [done t r,p]) (done t r) := by
  intro actual h
  obtain ⟨st,cx,e,o,_,_,code,rfl,d⟩ := h
  rcases reveal d code (by decide) with b | step
  · exact b.selected (by rw [code]; rfl)
  change Clause cfg .stat_block_1 st cx e o at step
  cases step with
  | red_stat_block_1 _ after _ stmt val _ _ _ _ =>
    change op {} "stat_block_1"
      [op {} "out_ter" [after.val,op {} "res_normal" [val.val]],stmt.val] = _ at code
    have normal := (normal_stored (pair_args (unwrap r905 code).2).1).2
    rw [normal] at abrupt
    exact False.elim (abrupt rfl)

end JsProof.JSCert.Typed.Invariant.Sequence
