import JPreservationSwitchFall

/-!
A later clause with a nonempty payload replaces the saved slot.
Abrupt non-throw results are intercepted so that UpdateEmpty is
applied to the same saved slot before the transfer is propagated.
-/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved}

theorem chosen (hp : Regular st prior v)
    (eq : w.val = Loop.update m.val (result "normal" v.val)) :
    w = choose (F.res_value_1 hp.record ≠ F.resvalue_empty_0) (F.res_value_1 hp.record) m :=
  Subtype.ext (eq.trans (Loop.choose_eq (x := hp.record) (b := m)
    (hp.result.clean hp.state) rfl).symm)

theorem fall_normal (hm : m.val.ok = true) (hp : Regular st prior v) (hq : q.val.ok = true)
    (eq : w.val = Loop.update m.val (result "normal" v.val))
    (next : Exact cfg st cx (F.stat_switch_nodefault_5_2 w q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_6_3 m prior q) o := by
  have choice := chosen hp eq
  have d := Execution.Derives.red_stat_switch_nodefault_6_normal st st cx hp.record m w q o
    hp.normal choice next.run
  rw [Report.identify hp] at d
  refine received (node_eq r959 (three_ok hm hp.clean hq)) (by decide)
    (i := .stat_switch_nodefault_6) rfl ?_ hp.state hp.value d ?_
  · rw [hp.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_6_normal _ after _ recd old value rest _ _ selected child =>
    obtain ⟨rfl,eqOut,rfl⟩ := fields3 (unwrap r959 code).2
    have align := Report.read hp (s := after) (res := recd) eqOut
    rw [align.2,← choice] at selected
    rw [align.1,selected] at child
    exact next.unique child
  | red_stat_switch_nodefault_6_abrupt after _ _ recd _ _ _ jumped _ _ =>
    have align := Report.read hp (s := after) (res := recd) (fields3 (unwrap r959 code).2).2.1
    rw [align.2] at jumped
    exact False.elim (((abrupt_iff hp).mp jumped) rfl)

theorem fall_jump (old : Sequence.Saved st.val m.val) (hp : Transfer st prior r)
    (hq : q.val.ok = true) (final : o.val = done st.val (Sequence.fill m.val r)) :
    Exact cfg st cx (F.stat_switch_nodefault_6_3 m prior q) o := by
  have jumped := (abrupt_iff hp.toReport).mpr hp.abrupt
  have d := Execution.Derives.red_stat_switch_nodefault_6_abrupt (cfg := cfg) st st cx hp.record
    (F.res_overwrite_value_if_empty_2 m hp.record) q m jumped hp.not_throw rfl
  have wrote := Subtype.ext ((hp.write old).trans final.symm)
  rw [hp.identify,wrote] at d
  refine rule (node_eq r959 (three_ok (old.normal.clean hp.state) hp.clean hq)) (by decide)
    (i := .stat_switch_nodefault_6) rfl d ?_ ?_
  · intro term out code skip
    apply False.elim
    apply Sequence.intercepted skip
    rw [code,hp.actual]
    exact hp.caught
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_6_normal _ after _ recd _ _ _ _ regular _ _ =>
    have align := hp.read (s := after) (res := recd) (fields3 (unwrap r959 code).2).2.1
    rw [align.2] at regular
    exact False.elim (hp.not_normal regular)
  | red_stat_switch_nodefault_6_abrupt after _ _ recd _ _ previous _ _ selected =>
    obtain ⟨rfl,eqOut,_⟩ := fields3 (unwrap r959 code).2
    have align := hp.read (s := after) (res := recd) eqOut
    rw [align.2] at selected
    rw [align.1,selected]
    exact wrote

end JsProof.JSCert.Typed.Invariant.Switch
