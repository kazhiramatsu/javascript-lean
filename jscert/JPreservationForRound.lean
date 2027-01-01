import JPreservationForInitialize

/-!
A compositional step for loops with both a test and an update. Keep
the three post-states distinct. One can prepend arbitrarily many
rounds to any proven tail beginning at the state after the update.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Switch (Exact direct fields5 fields6)
variable {cfg : Input} {st next : St} {cx : Ctx} {o prior : Out}
variable {labs : Switch.Labels} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r x v : T}

variable {middle post : St} {test : Branch.Expr} {slot : Switch.Saved}

theorem off (hl : labs.val.ok = true) (hc : change.val.ok = true)
    (hp : p.val.ok = true) (read : Branch.Test cfg st.val cx.val test.val next.val false)
    (finish : Switch.Regular next o m) :
    Exact cfg st cx (F.stat_for_2_5 labs m (F.Some_1 test) change p) o :=
  tested hl (finish.value.clean finish.state) hc hp read (idle hl read.source.clean hc hp finish)

theorem again (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (report : Switch.Report st prior r)
    (repeatable : Loop.ordinary r = true ∨ Loop.skip labs.val r = true)
    (step : Exact cfg st cx (F.stat_for_8_5 labs m guard change p) o) :
    Exact cfg st cx (F.stat_for_6_6 labs m guard change p report.record) o := by
  have normal := Loop.normal_iff (x := report.record) report.state report.result
  have skip := Loop.skip_iff (x := report.record) (labs := labs) report.state report.result hl
  have hit := repeatable.imp normal.mpr skip.mpr
  have notBreak : F.res_type_1 report.record ≠ F.restype_break_0 := by
    intro bad
    have br : F.restype_break_0.val = atom "restype_break" := node_eq r478 rfl
    rcases hit with same | same
    · have base : F.restype_normal_0.val = atom "restype_normal" := node_eq r480 rfl
      have clash := base.symm.trans ((congrArg Subtype.val (same.symm.trans bad)).trans br)
      exact (by decide : ("restype_normal" : String) ≠ "restype_break") (congrArg T.tag clash)
    · have base : F.restype_continue_0.val = atom "restype_continue" := node_eq r479 rfl
      have clash := base.symm.trans ((congrArg Subtype.val (same.1.symm.trans bad)).trans br)
      exact (by decide : ("restype_continue" : String) ≠ "restype_break") (congrArg T.tag clash)
  have hr := report.result.clean report.state
  exact no_break hl hm hg hc hp hr (.inl notBreak) (progress hl hm hg hc hp hr hit step)

theorem prepend (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hs : slot.val.ok = true) (hp : p.val.ok = true)
    (read : Branch.Test cfg st.val cx.val test.val next.val true)
    (run : Exact cfg next cx p prior) (report : Switch.Report middle prior r)
    (save : slot.val = Loop.update m.val r)
    (repeatable : Loop.ordinary r = true ∨ Loop.skip labs.val r = true)
    (update : Local.Evaluation cfg middle cx x post v)
    (tail : Exact cfg post cx (F.stat_for_2_5 labs slot (F.Some_1 test)
      (F.Some_1 update.expr) p) o) :
    Exact cfg st cx (F.stat_for_2_5 labs m (F.Some_1 test) (F.Some_1 update.expr) p) o := by
  have hg := some_clean (e := test) read.source.clean
  have hc := some_clean (e := update.expr) update.source.clean
  apply tested hl hm hc hp read
  apply active hl hm read.source.clean hc hp read.final
  apply body hl hm hg hc hp run
  apply pending hl hm hg hc hp report save
  apply again hl hs hg hc hp report repeatable
  exact increment hl hs hg hp update tail

end JsProof.JSCert.Typed.Invariant.ForLoop
