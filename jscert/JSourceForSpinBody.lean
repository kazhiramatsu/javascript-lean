import JSourceForSpinAdvance

/-! Invert the body, carry the completion value and exclude a premature exit. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script
open Switch (Exact fields5 fields6)
open ForLoop (no_init no_init_clean)
variable {labs : E (.seq .t_label)} {p : E .t_stat} {guard change : E (.opt .t_expr)}
  {m slot : E .t_resvalue} {record : E .t_res} {prior : E .t_out} {r : T} {n : Nat}

theorem Spin.body (hl : labs.val.ok = true) (hm : m.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (first : Exact cfg st cx p prior)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_4_5 labs m guard change p) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_5_6 labs m guard prior change p) out) := by
  refine Spin.direct run (node_eq r924 (Catch.five_ok hl hm hg hc hp))
    (by decide) (tagged := .stat_for_4) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_4 _ _ _ _ _ _ _ _ _ prev child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := fields5 (unwrap r924 code).2
    rw [first.unique prev.erase] at child
    exact child

theorem Spin.pending (hl : labs.val.ok = true) (hm : m.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (report : Switch.Report post prior r) (update : slot.val = Loop.update m.val r)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_5_6 labs m guard prior change p) out)) :
    Control.Bounded cfg n (.stat post cx (F.stat_for_6_6 labs slot guard change p report.record) out) := by
  have saved : slot = choose (F.res_value_1 report.record ≠ F.resvalue_empty_0)
      (F.res_value_1 report.record) m :=
    Subtype.ext (update.trans (Loop.choose_eq (x := report.record) (b := m)
      (report.result.clean report.state) rfl).symm)
  have code : (F.stat_for_5_6 labs m guard prior change p).val = .node "stat_for_5"
      [labs.val,m.val,guard.val,prior.val,change.val,p.val] :=
    node_eq r925 (Switch.Defaults.six hl hm hg report.clean hc hp)
  generalize F.stat_for_5_6 labs m guard prior change p = term at code run
  rcases run.inspect code (by decide) with skip | rule
  · exact False.elim (ForLoop.must_visit code (by rw [code,report.actual]; rfl) skip.allowed)
  change Control.Layer (Control.Bounded cfg n) .stat_for_5 st cx term out at rule
  cases rule with
  | red_stat_for_5 _ s _ _ _ val recd _ _ _ _ eq child =>
    obtain ⟨rfl,rfl,rfl,same,rfl,rfl⟩ := fields6 (unwrap r925 code).2
    obtain ⟨rfl,rfl⟩ := report.read (s := s) (res := recd) same
    rw [← saved] at eq
    rw [eq] at child
    exact child

theorem Spin.again (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (report : Switch.Report st prior r)
    (repeatable : Loop.ordinary r = true ∨ Loop.skip labs.val r = true)
    (run : Control.Bounded cfg (n+2) (.stat st cx (F.stat_for_6_6 labs m guard change p report.record) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_8_5 labs m guard change p) out) := by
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
  exact Spin.progress hl hm hg hc hp hr hit (Spin.no_break hl hm hg hc hp hr (.inl notBreak) run)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.body
#print axioms JsProof.JSCert.Source.Spin.pending
#print axioms JsProof.JSCert.Source.Spin.again
