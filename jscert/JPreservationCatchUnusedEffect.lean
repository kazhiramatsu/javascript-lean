import JPreservationCatchUnused

/-! A catch skipped by an ordinary or non-throwing abrupt exit
    requires syntax and typing only. No computation of it is assumed. -/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {s c body t r k p f u q : T}


theorem unused_exists (first : Effect cfg s c body t r)
    (notThrow : (r.atN 0).tag ≠ "restype_throw")
    (name : Name k) (src : Source .t_stat p) (typed : Has .t_stat p)
    (tail : Tail cfg t c r f u q) :
    Has .t_stat (recover body k p f) ∧ ∃ o, Runs cfg s c (recover body k p f) o := by
  let start : St := ⟨s,first.origin.1⟩
  let cx : Ctx := ⟨c,first.origin.2⟩
  let after : St := ⟨t,first.typed⟩
  let saved : E .t_res := ⟨r,first.result.typed first.final⟩
  let main : Stmt := ⟨body,first.statement⟩
  let key : E .t_string := ⟨k,name.typed⟩
  let stmt : Stmt := ⟨p,typed⟩
  let clause := F.Some_1 (F.sym42 key stmt)
  have eval : Execution.Derives cfg (.stat start cx main (F.out_ter_2 after saved)) := by
    apply Runs.typed
    change Runs cfg s c body (op {} "out_ter" [t,r])
    rw [emit first.final first.result]
    exact first.witness
  obtain ⟨fin,o,ef,last⟩ := Tail.admits (st := after) (cx := cx) (prior := saved)
    tail (first.result.clean first.final)
  have ok := no_throw (x := saved) first.final first.result notThrow rfl
  have step := Execution.Derives.red_stat_try_1_no_throw start after cx saved clause fin o ok last
  have run := Execution.Derives.red_stat_try start cx main clause fin o _ eval step
  have code : (F.stat_try_3 main clause fin).val = recover body k p f := by
    change op {} "stat_try" [body,op {} "Some" [op {} "," [k,p]],fin.val] = _
    rw [ef]
    exact recover_code first.source name src tail.source
  exact ⟨code ▸ (F.stat_try_3 main clause fin).property,o.val,Runs.adjust run rfl rfl code rfl⟩

theorem unused (first : Effect cfg s c body t r) (notThrow : (r.atN 0).tag ≠ "restype_throw")
    (name : Name k) (src : Source .t_stat p) (typed : Has .t_stat p)
    (tail : Tail cfg t c r f u q) :
    Effect cfg s c (recover body k p f) u q := by
  obtain ⟨stmt,out,run⟩ := unused_exists first notThrow name src typed tail
  obtain ⟨state,valid,last,done⟩ := tail.closed first.final first.typed first.result
  have forced : Forces cfg s c (recover body k p f) (Window.done u q) :=
    unhandled_forced first notThrow name src tail
  exact ⟨first.state,first.context,recover_source first.source name src tail.source,
    stmt,state,valid,first.frame.trans last,done,(forced run) ▸ run,forced⟩

end JsProof.JSCert.Typed.Invariant.Catch
