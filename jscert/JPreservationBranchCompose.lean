import JPreservationBranchSelected

/-!
Compose the guard and its selected arm, including effects, abrupt
completions and the implicit else branch. An arbitrary old witness for
the guard, the branch, or their composition need not be supplied.
-/
namespace JsProof.JSCert.Typed.Invariant.Branch
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c x t p q u r : T} {b : Bool}

theorem Arms.witness (st mid : St) (cx : Ctx) (state : StateOK mid.val)
    (arms : Arms cfg mid.val cx.val b p q u r) :
    ∃ (stmt : Stmt) (alt : E (.opt .t_stat)) (out : Out),
      stmt.val = p ∧ alt.val = q ∧ out.val = done u r ∧
      Execution.Derives cfg (.stat st cx (F.stat_if_1_3 (receipt mid b) stmt alt) out) := by
  cases arms with
  | @positive body other _ _ taken _ typed =>
    let stmt : Stmt := ⟨p,taken.statement⟩
    let alt : E (.opt .t_stat) := ⟨q,typed⟩
    obtain ⟨out,form,derives⟩ := Runs.project (s := mid) (c := cx) (e := stmt) taken.witness
    exact ⟨stmt,alt,out,rfl,rfl,form,.red_stat_if_1_true _ _ _ _ _ _ derives⟩
  | @negative body other _ _ _ typed taken =>
    let stmt : Stmt := ⟨p,typed⟩
    let alt : Stmt := ⟨other,taken.statement⟩
    obtain ⟨out,form,derives⟩ := Runs.project (s := mid) (c := cx) (e := alt) taken.witness
    exact ⟨stmt,F.Some_1 alt,out,rfl,node_eq (k := "Some") r70 (single_ok taken.source.clean),
      form,.red_stat_if_1_false _ _ _ _ _ _ derives⟩
  | @skip body _ typed =>
    exact ⟨⟨p,typed⟩,F.None_0,F.out_ter_2 mid F.resvalue_empty_0,rfl,rfl,
      emit_normal state .empty,.red_stat_if_1_false_implicit _ _ _ _⟩

theorem branch_exists (test : Test cfg s c x t b) (arms : Arms cfg t c b p q u r) :
    Runs cfg s c (branch x p q) (done u r) := by
  let st : St := ⟨s,test.start⟩
  let cx : Ctx := ⟨c,test.env⟩
  let expr : Expr := ⟨x,test.expression⟩
  let mid : St := ⟨t,test.typed⟩
  obtain ⟨stmt,alt,out,left,right,form,selected⟩ := Arms.witness st mid cx test.final arms
  have converted := test.invoke (st := st) (cx := cx) (p := expr) rfl rfl rfl
  have step := Execution.Derives.red_stat_if st cx expr stmt alt _ out converted selected
  refine Runs.adjust step rfl rfl ?_ form
  change op {} "stat_if" [x,stmt.val,alt.val] = _
  rw [left,right]
  exact node_eq r932 (three_ok test.source.clean arms.source.1.clean arms.source.2.clean)

theorem compose (test : Test cfg s c x t b) (arms : Arms cfg t c b p q u r) :
    Effect cfg s c (branch x p q) u r := by
  obtain ⟨final,typed,frame,res⟩ := arms.closed test.final test.typed
  exact ⟨test.state,test.context,branch_source test.source arms,branch_typed test arms,
    final,typed,test.frame.trans frame,res,branch_exists test arms,branch_forced test arms⟩

end JsProof.JSCert.Typed.Invariant.Branch
