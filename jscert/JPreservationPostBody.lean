import JPreservationPostPending

/-! The first body runs unconditionally. Every derivation supplies
    the same post-store when the body has an Effect certificate. -/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private theorem empty_slot : F.resvalue_empty_0.val = emptyRV := rfl

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

theorem start_iff (ready : Ready s c l e p emptyRV) :
    Runs cfg s c (loop l e p) out ↔ Runs cfg s c (beginAt l e p emptyRV) out := by
  constructor
  · rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
    unfold loop at code
    rcases reveal d code (by decide) with b | rule
    · exact False.elim (b.invalid (by rw [code]; rfl))
    change Clause cfg .stat_do_while st cx x o at rule
    cases rule with
    | red_stat_do_while _ _ labs body expr _ child =>
      change op {} "stat_do_while" [labs.val,body.val,expr.val] = _ at code
      obtain ⟨a,b,d⟩ := triple (unwrap r910 code).2
      refine Runs.adjust child entry env ?_ rfl
      change op {} "stat_do_while_1" [labs.val,body.val,expr.val,F.resvalue_empty_0.val] = _
      rw [a,b,d,empty_slot]
      exact (at_body ready)
  · intro run
    obtain ⟨o,eq,d⟩ := ready.take (at_body ready) run
    have empty : ready.rv = F.resvalue_empty_0 := Subtype.ext empty_slot.symm
    rw [empty] at d
    have code : (F.stat_do_while_3 ready.labs ready.stmt ready.x).val = loop l e p :=
      node_eq (k := "stat_do_while") r910 (three_ok ready.labels.clean ready.body.clean ready.expression.clean)
    exact Runs.adjust (.red_stat_do_while ready.st ready.cx ready.labs ready.stmt ready.x o d) rfl rfl code eq

theorem step_at (ready : Ready s c l e p v) (eff : Effect cfg s c p t r) :
    Within cfg (n+1) s c (beginAt l e p v) out →
    finish l t (update v r) r out (Within cfg n t c (testAt l e p (update v r)) out) := by
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold beginAt at code
  rcases d.inspect code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_do_while_1 st cx x o at rule
  cases rule with
  | red_stat_do_while_1 _ _ labs body expr rv receipt _ selected child =>
    change op {} "stat_do_while_1" [labs.val,body.val,expr.val,rv.val] = _ at code
    obtain ⟨lab,arm,cond,saved⟩ := Catch.quad (unwrap r911 code).2
    have same := eff.force (Runs.adjust selected.erase entry env arm rfl)
    apply pending_at (ready.move eff.final eff.typed eff.frame) eff.result
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_do_while_2" [labs.val,body.val,expr.val,rv.val,receipt.val] = _
    rw [lab,arm,cond,saved,same]
    exact node_eq r912 (clean ready (Outcome.clean (.terminated eff.final eff.result)))

theorem step_iff (ready : Ready s c l e p v) (eff : Effect cfg s c p t r) :
    Runs cfg s c (beginAt l e p v) out ↔
    finish l t (update v r) r out (Runs cfg t c (testAt l e p (update v r)) out) := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    cases n with
    | zero => exact False.elim tree.zero
    | succ => exact (step_at ready eff tree).map Within.erase
  · intro finish
    have after := ready.move eff.final eff.typed eff.frame
    have run := (pending_iff ready.typed after eff.result).mpr finish
    obtain ⟨child,same,selected⟩ := Runs.project (s := ready.st) (c := ready.cx)
      (e := ready.stmt) eff.witness
    have code : (F.stat_do_while_2_5 ready.labs ready.stmt ready.x ready.rv child).val =
        pending l e p v t r := by
      change op {} "stat_do_while_2" [l,p,e,v,child.val] = _
      rw [same]
      exact node_eq r912 (clean ready (Outcome.clean (.terminated eff.final eff.result)))
    obtain ⟨o,eq,next⟩ := ready.take code run
    have d := Execution.Derives.red_stat_do_while_1 ready.st ready.cx
      ready.labs ready.stmt ready.x ready.rv child o selected next
    exact Runs.adjust d rfl rfl (at_body ready) eq

end JsProof.JSCert.Typed.Invariant.PostLoop
