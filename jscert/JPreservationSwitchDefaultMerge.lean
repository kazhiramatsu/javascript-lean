import JPreservationSwitchEntry

/-!
The A and B fall-through rules use a typed normal prior, unlike the
no-default continuation's explicit type test. The accumulated value is
overwritten only by a nonempty statement list completion.
-/
namespace JsProof.JSCert.Typed.Invariant.Switch.Defaults
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved} {d : Body} {tail : Rows}

theorem choice (hp : Regular st prior v)
    (eq : w.val = Loop.update m.val (result "normal" v.val)) :
    w = choose (v ≠ F.resvalue_empty_0) v m := by
  have aligned : F.res_value_1 hp.record = v := by
    apply Subtype.ext
    have read : (F.res_value_1 hp.record).val = hp.record.val.atN 1 :=
      compute_eq (k := "res_value") r477 (single_ok (hp.result.clean hp.state)) rfl
    exact read.trans (Shape.normal_stable hp.value hp.state)
  have includeLast := chosen hp eq
  rw [aligned] at includeLast
  exact includeLast

theorem fall_normal (hm : m.val.ok = true) (hp : Regular st prior v) (hq : q.val.ok = true)
    (eq : w.val = Loop.update m.val (result "normal" v.val))
    (next : Exact cfg st cx (F.stat_switch_default_7_2 w q) o) :
    Exact cfg st cx (F.stat_switch_default_8_3 m prior q) o := by
  have saved := choice hp eq
  have d := Execution.Derives.red_stat_switch_default_8_normal st st cx m v w q o saved next.run
  rw [Regular.identify hp] at d
  refine received (node_eq r944 (three_ok hm hp.clean hq)) (by decide)
    (i := .stat_switch_default_8) rfl ?_ hp.state hp.value d ?_
  · rw [hp.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_default_8_normal after _ _ old new value rest _ selected child =>
    obtain ⟨rfl,eqOut,rfl⟩ := fields3 (unwrap r944 code).2
    obtain ⟨rfl,rfl⟩ := Regular.recover hp eqOut
    rw [← saved] at selected
    rw [selected] at child
    exact next.unique child
  | red_stat_switch_default_8_abrupt after _ _ recd _ _ jumped _ =>
    have align := Report.read hp (s := after) (res := recd) (fields3 (unwrap r944 code).2).2.1
    rw [align.2] at jumped
    exact False.elim (((abrupt_iff hp).mp jumped) rfl)

theorem fall_jump (old : Sequence.Saved st.val m.val) (hp : Transfer st prior r)
    (hq : q.val.ok = true) (final : o.val = done st.val (Sequence.fill m.val r)) :
    Exact cfg st cx (F.stat_switch_default_8_3 m prior q) o := by
  have jumped := (abrupt_iff hp.toReport).mpr hp.abrupt
  have d := Execution.Derives.red_stat_switch_default_8_abrupt (cfg := cfg) st st cx hp.record
    q m jumped hp.not_throw
  have wrote := Subtype.ext ((hp.write old).trans final.symm)
  rw [hp.identify,wrote] at d
  refine rule (node_eq r944 (three_ok (old.normal.clean hp.state) hp.clean hq)) (by decide)
    (i := .stat_switch_default_8) rfl d ?_ ?_
  · intro term out code skip
    apply False.elim
    apply Sequence.intercepted skip
    rw [code,hp.actual]
    exact hp.caught
  intro term out code step
  cases step with
  | red_stat_switch_default_8_normal after _ _ _ v _ _ _ _ _ =>
    exact False.elim (hp.reject (s := after) (v := v) (fields3 (unwrap r944 code).2).2.1)
  | red_stat_switch_default_8_abrupt after _ _ recd _ previous _ _ =>
    obtain ⟨rfl,eqOut,_⟩ := fields3 (unwrap r944 code).2
    have align := hp.read (s := after) (res := recd) eqOut
    rw [align.1,align.2]
    exact wrote

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
