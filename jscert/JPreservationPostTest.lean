import JPreservationPostBody

/-! Re-enter the body exactly when the post-test yields true. -/
namespace JsProof.JSCert.Typed.Invariant.PostLoop
open Concrete Total Window Control
open Loop (Ready update mode Mode ordinary stop skip targeted skip_iff stop_iff normal_iff Returned Labels Slot)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}

private theorem true_receipt (s : St) :
    F.vret_2 s (F.value_prim_1 (F.prim_bool_1 F.true_0)) = Branch.receipt s true := rfl

private theorem false_receipt (s : St) :
    F.vret_2 s (F.value_prim_1 (F.prim_bool_1 F.false_0)) = Branch.receipt s false := rfl

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem test_at {b : Bool} (ready : Ready s c l e p v) (test : Branch.Test cfg s c e t b) :
    Within cfg (n+1) s c (testAt l e p v) out → Within cfg n s c (guardAt l e p v t b) out := by
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold testAt at code
  rcases d.inspect code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_do_while_6 st cx x o at rule
  cases rule with
  | red_stat_do_while_6 _ _ labs body expr rv receipt _ converted child =>
    change op {} "stat_do_while_6" [labs.val,body.val,expr.val,rv.val] = _ at code
    obtain ⟨lab,arm,q,saved⟩ := Catch.quad (unwrap r916 code).2
    have delivered := (test.characterize entry env q).mp converted.erase
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_do_while_7" [labs.val,body.val,expr.val,rv.val,receipt.val] = _
    rw [lab,arm,q,saved,delivered]
    exact node_eq r917 (clean ready (Branch.answer_flag test.final b))

theorem test_iff {b : Bool} (ready : Ready s c l e p v) (test : Branch.Test cfg s c e t b) :
    Runs cfg s c (testAt l e p v) out ↔ Runs cfg s c (guardAt l e p v t b) out := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    cases n with
    | zero => exact False.elim tree.zero
    | succ => exact (test_at ready test tree).erase
  · intro run
    let mid : St := ⟨t,test.typed⟩
    let receipt := Branch.receipt mid b
    have input : (F.stat_do_while_7_5 ready.labs ready.stmt ready.x ready.rv receipt).val =
        guardAt l e p v t b := by
      change op {} "stat_do_while_7" [l,p,e,v,receipt.val] = _
      rw [show receipt.val = answer t (flag b) from Branch.receipt_eq test.final b]
      exact node_eq r917 (clean ready (Branch.answer_flag test.final b))
    obtain ⟨o,eq,next⟩ := ready.take input run
    have first := test.invoke (st := ready.st) (cx := ready.cx) (p := ready.x) rfl rfl rfl
    exact Runs.adjust (.red_stat_do_while_6 ready.st ready.cx ready.labs ready.stmt
      ready.x ready.rv receipt o first next) rfl rfl (at_test ready) eq

theorem guard_false (start : Has .t_state s) (ready : Ready t c l e p v) :
    Runs cfg s c (guardAt l e p v t false) out ↔ out = normalOut t v := by
  constructor
  · rintro ⟨st,cx,x,o,_,_,code,rfl,d⟩
    unfold guardAt at code
    rcases reveal d code (by decide) with bypass | rule
    · exact False.elim (bypass.invalid (by rw [code]; rfl))
    change Clause cfg .stat_do_while_7 st cx x o at rule
    cases rule with
    | red_stat_do_while_7_true _ after _ labs body expr rv _ _ =>
      rw [true_receipt] at code
      change op {} "stat_do_while_7" [labs.val,body.val,expr.val,rv.val,(Branch.receipt after true).val] = _ at code
      have received := (Catch.quint (unwrap r917 code).2).2.2.2.2
      cases (Branch.read_receipt received).2
    | red_stat_do_while_7_false _ after _ labs body expr rv =>
      rw [false_receipt] at code
      change op {} "stat_do_while_7" [labs.val,body.val,expr.val,rv.val,(Branch.receipt after false).val] = _ at code
      obtain ⟨_,_,_,saved,received⟩ := Catch.quint (unwrap r917 code).2
      have same := (Branch.read_receipt received).1
      change op {} "out_ter" [after.val,op {} "res_normal" [rv.val]] = _
      rw [same,saved,emit_normal ready.state ready.saved]
  · intro eq
    have d := Execution.Derives.red_stat_do_while_7_false (cfg := cfg) ⟨s,start⟩ ready.st ready.cx
      ready.labs ready.stmt ready.x ready.rv
    refine Runs.adjust d rfl rfl ?_ ((emit_normal ready.state ready.saved).trans eq.symm)
    rw [false_receipt]
    change op {} "stat_do_while_7" [l,p,e,v,(Branch.receipt ready.st false).val] = _
    rw [Branch.receipt_eq ready.state]
    exact node_eq r917 (clean ready (Branch.answer_flag ready.state false))

theorem guard_at (ready : Ready t c l e p v) :
    Within cfg n s c (guardAt l e p v t true) out → Within cfg n t c (beginAt l e p v) out := by
  rintro ⟨st,cx,x,o,_,env,code,rfl,d⟩
  unfold guardAt at code
  rcases d.grow.inspect code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_do_while_7 st cx x o at rule
  cases rule with
  | red_stat_do_while_7_false _ after _ labs body expr rv =>
    rw [false_receipt] at code
    change op {} "stat_do_while_7" [labs.val,body.val,expr.val,rv.val,
      (Branch.receipt after false).val] = _ at code
    have received := (Catch.quint (unwrap r917 code).2).2.2.2.2
    cases (Branch.read_receipt received).2
  | red_stat_do_while_7_true _ after _ labs body expr rv _ child =>
    rw [true_receipt] at code
    change op {} "stat_do_while_7" [labs.val,body.val,expr.val,rv.val,
      (Branch.receipt after true).val] = _ at code
    obtain ⟨lab,arm,q,saved,received⟩ := Catch.quint (unwrap r917 code).2
    have same := (Branch.read_receipt received).1
    refine Within.adjust child same env ?_ rfl
    change op {} "stat_do_while_1" [labs.val,body.val,expr.val,rv.val] = _
    rw [lab,arm,q,saved]
    exact at_body ready

theorem guard_true (start : Has .t_state s) (ready : Ready t c l e p v) :
    Runs cfg s c (guardAt l e p v t true) out ↔ Runs cfg t c (beginAt l e p v) out := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (guard_at ready tree).erase
  · intro run
    obtain ⟨o,eq,next⟩ := ready.take (at_body ready) run
    have d := Execution.Derives.red_stat_do_while_7_true ⟨s,start⟩ ready.st ready.cx
      ready.labs ready.stmt ready.x ready.rv o next
    refine Runs.adjust d rfl rfl ?_ eq
    rw [true_receipt]
    change op {} "stat_do_while_7" [l,p,e,v,(Branch.receipt ready.st true).val] = _
    rw [Branch.receipt_eq ready.state]
    exact node_eq r917 (clean ready (Branch.answer_flag ready.state true))

end JsProof.JSCert.Typed.Invariant.PostLoop
