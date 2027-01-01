import JPreservationForGuard

/-!
Execution takes the path of run_stat_for_loop (JsInterpreter.v
2237–2264, JsCorrectness.v 5814–5840). A terminating body always
updates the slot and dispatches on its label before a possible
propagation. This guard is not an extra premise of Typed.Derives.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

open Switch (Exact direct fields5 fields6)

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out}
variable {labs : Switch.Labels} {e : Branch.Expr} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r : T}

variable {v : Switch.Saved} {prior : Out} {recd : E .t_res}

attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem body (hl : labs.val.ok = true) (hm : m.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (first : Exact cfg st cx p prior)
    (thenDo : Exact cfg st cx (F.stat_for_5_6 labs m guard prior change p) o) :
    Exact cfg st cx (F.stat_for_4_5 labs m guard change p) o := by
  refine direct (node_eq r924 (Catch.five_ok hl hm hg hc hp))
    (by decide) (i := .stat_for_4) rfl rfl
    (.red_stat_for_4 _ _ _ _ _ _ _ _ _ first.run thenDo.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_4 _ _ _ _ _ _ _ _ _ prev child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := fields5 (unwrap r924 code).2
    rw [first.unique prev] at child
    exact thenDo.unique child

theorem must_visit {t : Ext} {args : List T} (form : t.val = .node "stat_for_5" args)
    (delivered : (t.val.atN 3).tag = "out_ter") :
    ¬Execution.canPropagate t := fun allow => allow (.inr ⟨by rw [form]; rfl,delivered⟩)

theorem pending (hl : labs.val.ok = true) (hm : m.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (report : Switch.Report next prior r) (update : v.val = Loop.update m.val r)
    (thenDo : Exact cfg next cx (F.stat_for_6_6 labs v guard change p report.record) o) :
    Exact cfg st cx (F.stat_for_5_6 labs m guard prior change p) o := by
  have saved : v = choose (F.res_value_1 report.record ≠ F.resvalue_empty_0)
      (F.res_value_1 report.record) m :=
    Subtype.ext (update.trans (Loop.choose_eq (x := report.record) (b := m)
      (report.result.clean report.state) rfl).symm)
  have step := Execution.Derives.red_stat_for_5 st next cx labs m v report.record guard
    change p o saved thenDo.run
  rw [report.identify] at step
  refine Switch.rule (node_eq r925 (Switch.Defaults.six hl hm hg report.clean hc hp))
    (by decide) (i := .stat_for_5) rfl step ?_ ?_
  · intro t u code skip
    exact False.elim (must_visit code (by rw [code,report.actual]; rfl) skip.allowed)
  intro term out code rule
  cases rule with
  | red_stat_for_5 _ s _ _ _ val recd _ _ _ _ eq child =>
    obtain ⟨rfl,rfl,rfl,same,rfl,rfl⟩ := fields6 (unwrap r925 code).2
    obtain ⟨rfl,rfl⟩ := report.read (s := s) (res := recd) same
    rw [← saved] at eq
    rw [eq] at child
    exact thenDo.unique child

theorem consume (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (hr : recd.val.ok = true) (done : Switch.Regular st o m)
    (hit : F.res_type_1 recd = F.restype_break_0 ∧ holds (F.res_label_in_2 recd labs)) :
    Exact cfg st cx (F.stat_for_6_6 labs m guard change p recd) o := by
  have step := Execution.Derives.red_stat_for_6_break (cfg := cfg) st cx labs m recd guard change p hit
  rw [Switch.Regular.identify done] at step
  have ready := done.value.clean done.state
  refine direct (node_eq r926 (Switch.Defaults.six hl ready hg hc hp hr))
    (by decide) (i := .stat_for_6) rfl rfl step ?_
  intro term out code rule
  cases rule with
  | red_stat_for_6_break =>
    obtain ⟨_,rfl,_,_,_,_⟩ := fields6 (unwrap r926 code).2
    exact Switch.Regular.identify done
  | red_stat_for_6_not_break _ _ _ _ _ _ _ _ _ miss _ =>
    obtain ⟨rfl,_,_,_,_,rfl⟩ := fields6 (unwrap r926 code).2
    exact False.elim (miss.elim (fun h => h hit.1) (fun h => h hit.2))

end JsProof.JSCert.Typed.Invariant.ForLoop
