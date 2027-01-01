import JPreservationCatchCompose
import JPreservationLoopGuards

/-!
JsPrettyRules.v red_stat_try_1_no_throw. For an installed catch the
only entry to the handler would require an actual throw. This covers
normal completion and non-throwing abrupt exits. A present finalizer
is still mandatory and receives the post-body state.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {s c body t r k p f u q : T}


theorem no_throw {x : E .t_res} (state : StateOK t) (complete : Result t r)
    (notThrow : (r.atN 0).tag ≠ "restype_throw") (eq : x.val = r) :
    F.res_type_1 x ≠ F.restype_throw_0 := by
  subst r
  intro same
  apply notThrow
  exact beq_iff_eq.mp ((Loop.type_iff state complete (x := x) (k := "restype_throw")
    (a := F.restype_throw_0) (node_eq (xs := []) r481 rfl)).mp same)

theorem unused_forced (state : StateOK t) (complete : Result t r)
    (notThrow : (r.atN 0).tag ≠ "restype_throw") (tail : Tail cfg t c r f u q) :
    Forces cfg s c (.node "stat_try_1" [done t r,arm k p,f]) (done u q) := by
  intro out run
  obtain ⟨st,cx,e,o,_,ctx,code,rfl,d⟩ := run
  rcases reveal d code (by decide) with b | examine
  · exact False.elim (b.must_visit code)
  change Clause cfg .stat_try_1 st cx e o at examine
  cases examine with
  | red_stat_try_1_no_throw _ after _ saved armPart fin _ _ next =>
    change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
      armPart.val,fin.val] = _ at code
    obtain ⟨res,_,handler⟩ := triple (unwrap r963 code).2
    obtain ⟨same,prior,ok⟩ := unroll_done res
    apply tail.forced state ok prior
    apply Runs.adjust next same ctx _ rfl
    change op {} "stat_try_4" [saved.val,fin.val] = _
    rw [handler]
    exact node_eq r966 (both_ok ok tail.source.clean)
  | red_stat_try_1_throw_no_catch _ after _ saved fin _ _ _ =>
    change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
      op {} "None" [],fin.val] = _ at code
    exact False.elim (none_ne_some (triple (unwrap r963 code).2).2.1)
  | red_stat_try_1_throw_catch _ _ after _ _ _ _ _ _ key saved stmt fin _ _ test _ _ _ _ _ _ =>
    change op {} "stat_try_1" [op {} "out_ter" [after.val,saved.val],
      op {} "Some" [op {} "," [key.val,stmt.val]],fin.val] = _ at code
    have seen := (triple (unwrap r963 code).2).1
    have exactResult := (Sequence.read_result (v := saved) seen).2
    exact False.elim (no_throw state complete notThrow exactResult test)

theorem unhandled_forced (first : Effect cfg s c body t r)
    (notThrow : (r.atN 0).tag ≠ "restype_throw")
    (name : Name k) (src : Source .t_stat p) (tail : Tail cfg t c r f u q) :
    Forces cfg s c (recover body k p f) (done u q) := by
  intro out run
  obtain ⟨st,cx,e,o,entry,ctx,code,rfl,d⟩ := run
  unfold recover at code
  rcases reveal d code (by decide) with b | step
  · exact False.elim (b.invalid (by rw [code]; rfl))
  change Clause cfg .stat_try st cx e o at step
  cases step with
  | red_stat_try _ _ stmt clause fin _ actual runBody next =>
    change op {} "stat_try" [stmt.val,clause.val,fin.val] = _ at code
    obtain ⟨program,ec,ef⟩ := triple (unwrap r962 code).2
    have prior := first.force (Runs.adjust runBody entry ctx program rfl)
    apply unused_forced (s := s) (k := k) (p := p) first.final first.result notThrow tail
    apply Runs.adjust next entry ctx _ rfl
    change op {} "stat_try_1" [actual.val,clause.val,fin.val] = _
    rw [prior,ec,ef]
    exact node_eq r963 (three_ok (Outcome.clean (.terminated first.final first.result))
      (arm_source name src).clean tail.source.clean)

end JsProof.JSCert.Typed.Invariant.Catch
