import JPreservationLoopPending
import JPreservationBranchSelected

/-!
The loop's initial state is distinct from the post-test state. The
body is evaluated only in the latter and the pending continuation
receives both its completion value and its post-store.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

private theorem true_receipt (s : St) :
    F.vret_2 s (F.value_prim_1 (F.prim_bool_1 F.true_0)) = Branch.receipt s true := rfl

private theorem false_receipt (s : St) :
    F.vret_2 s (F.value_prim_1 (F.prim_bool_1 F.false_0)) = Branch.receipt s false := rfl

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {n : Nat} {s c l e p v t r out : T}
variable {u : T}

theorem test_at {b : Bool} (ready : Ready s c l e p v) (test : Branch.Test cfg s c e t b) :
    Within cfg (n+1) s c (head l e p v) out → Within cfg n s c (guardAt l e p v t b) out := by
  rintro ⟨st,cx,x,o,entry,env,code,rfl,d⟩
  unfold head at code
  rcases d.inspect code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_while_1 st cx x o at rule
  cases rule with
  | red_stat_while_1 _ _ labs expr body rv receipt _ converted child =>
    change op {} "stat_while_1" [labs.val,expr.val,body.val,rv.val] = _ at code
    obtain ⟨lab,q,arm,saved⟩ := Catch.quad (unwrap r975 code).2
    have delivered := (test.characterize entry env q).mp converted.erase
    refine Within.adjust child entry env ?_ rfl
    change op {} "stat_while_2" [labs.val,expr.val,body.val,rv.val,receipt.val] = _
    rw [lab,q,arm,saved,delivered]
    exact node_eq r976 (ready.clean (Branch.answer_flag test.final b))

theorem test_iff {b : Bool} (ready : Ready s c l e p v) (test : Branch.Test cfg s c e t b) :
    Runs cfg s c (head l e p v) out ↔ Runs cfg s c (guardAt l e p v t b) out := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    cases n with
    | zero => exact False.elim tree.zero
    | succ => exact (test_at ready test tree).erase
  · intro run
    let mid : St := ⟨t,test.typed⟩
    let receipt := Branch.receipt mid b
    have input : (F.stat_while_2_5 ready.labs ready.x ready.stmt ready.rv receipt).val =
        guardAt l e p v t b := by
      change op {} "stat_while_2" [l,e,p,v,receipt.val] = _
      rw [show receipt.val = answer t (flag b) from Branch.receipt_eq test.final b]
      exact node_eq r976 (ready.clean (Branch.answer_flag test.final b))
    obtain ⟨o,eq,next⟩ := ready.take input run
    have first := test.invoke (st := ready.st) (cx := ready.cx) (p := ready.x) rfl rfl rfl
    exact Runs.adjust (.red_stat_while_1 ready.st ready.cx ready.labs ready.x
      ready.stmt ready.rv receipt o first next) rfl rfl ready.head eq

theorem guard_false (start : Has .t_state s) (ready : Ready t c l e p v) :
    Runs cfg s c (guardAt l e p v t false) out ↔ out = normalOut t v := by
  constructor
  · rintro ⟨st,cx,x,o,_,_,code,rfl,d⟩
    unfold guardAt at code
    rcases reveal d code (by decide) with bypass | rule
    · exact False.elim (bypass.invalid (by rw [code]; rfl))
    change Clause cfg .stat_while_2 st cx x o at rule
    cases rule with
    | red_stat_while_2_true _ after _ labs expr body rv _ _ _ _ =>
      rw [true_receipt] at code
      change op {} "stat_while_2" [labs.val,expr.val,body.val,rv.val,(Branch.receipt after true).val] = _ at code
      have received := (Catch.quint (unwrap r976 code).2).2.2.2.2
      cases (Branch.read_receipt received).2
    | red_stat_while_2_false _ after _ labs expr body rv =>
      rw [false_receipt] at code
      change op {} "stat_while_2" [labs.val,expr.val,body.val,rv.val,(Branch.receipt after false).val] = _ at code
      obtain ⟨_,_,_,saved,received⟩ := Catch.quint (unwrap r976 code).2
      have same := (Branch.read_receipt received).1
      change op {} "out_ter" [after.val,op {} "res_normal" [rv.val]] = _
      rw [same,saved,emit_normal ready.state ready.saved]
  · intro eq
    have d := Execution.Derives.red_stat_while_2_false (cfg := cfg) ⟨s,start⟩ ready.st ready.cx
      ready.labs ready.x ready.stmt ready.rv
    refine Runs.adjust d rfl rfl ?_ ((emit_normal ready.state ready.saved).trans eq.symm)
    rw [false_receipt]
    change op {} "stat_while_2" [l,e,p,v,(Branch.receipt ready.st false).val] = _
    rw [Branch.receipt_eq ready.state]
    exact node_eq r976 (ready.clean (Branch.answer_flag ready.state false))

theorem guard_at (ready : Ready t c l e p v) (effect : Effect cfg t c p u r) :
    Within cfg n s c (guardAt l e p v t true) out → Within cfg n t c (pending l e p v u r) out := by
  rintro ⟨st,cx,x,o,_,env,code,rfl,d⟩
  unfold guardAt at code
  rcases d.grow.inspect code (by decide) with bypass | rule
  · exact False.elim (bypass.invalid (by rw [code]; rfl))
  change Layer (Control.Bounded cfg n) .stat_while_2 st cx x o at rule
  cases rule with
  | red_stat_while_2_false _ after _ labs expr body rv =>
    rw [false_receipt] at code
    change op {} "stat_while_2" [labs.val,expr.val,body.val,rv.val,(Branch.receipt after false).val] = _ at code
    have received := (Catch.quint (unwrap r976 code).2).2.2.2.2
    cases (Branch.read_receipt received).2
  | red_stat_while_2_true _ after _ labs expr body rv result _ selected child =>
    rw [true_receipt] at code
    change op {} "stat_while_2" [labs.val,expr.val,body.val,rv.val,(Branch.receipt after true).val] = _ at code
    obtain ⟨lab,q,arm,saved,received⟩ := Catch.quint (unwrap r976 code).2
    have same := (Branch.read_receipt received).1
    have actual := effect.force (Runs.adjust selected.erase same env arm rfl)
    refine Within.adjust child same env ?_ rfl
    change op {} "stat_while_3" [labs.val,expr.val,body.val,rv.val,result.val] = _
    rw [lab,q,arm,saved,actual]
    exact node_eq r977 (ready.clean (Outcome.clean (.terminated effect.final effect.result)))

theorem guard_true (start : Has .t_state s) (ready : Ready t c l e p v)
    (effect : Effect cfg t c p u r) :
    Runs cfg s c (guardAt l e p v t true) out ↔ Runs cfg t c (pending l e p v u r) out := by
  constructor
  · intro run
    obtain ⟨n,tree⟩ := within_iff.mp run
    exact (guard_at ready effect tree).erase
  · intro run
    obtain ⟨child,same,selected⟩ := Runs.project (s := ready.st) (c := ready.cx)
      (e := ready.stmt) effect.witness
    have code : (F.stat_while_3_5 ready.labs ready.x ready.stmt ready.rv child).val =
        pending l e p v u r := by
      change op {} "stat_while_3" [l,e,p,v,child.val] = _
      rw [same]
      exact node_eq r977 (ready.clean (Outcome.clean (.terminated effect.final effect.result)))
    obtain ⟨o,eq,next⟩ := ready.take code run
    have d := Execution.Derives.red_stat_while_2_true ⟨s,start⟩ ready.st ready.cx
      ready.labs ready.x ready.stmt ready.rv child o selected next
    refine Runs.adjust d rfl rfl ?_ eq
    rw [true_receipt]
    change op {} "stat_while_2" [l,e,p,v,(Branch.receipt ready.st true).val] = _
    rw [Branch.receipt_eq ready.state]
    exact node_eq r976 (ready.clean (Branch.answer_flag ready.state true))

end JsProof.JSCert.Typed.Invariant.Loop
