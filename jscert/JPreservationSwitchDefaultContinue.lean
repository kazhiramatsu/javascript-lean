import JPreservationSwitchDefaultFields
import JPreservationSwitchDefaultMerge

/-! Completion of a matched pre-default case. A regular completion continues
    in the matched state. A jump uses UpdateEmpty and leaves before default. -/
namespace JsProof.JSCert.Typed.Invariant.Switch.Defaults
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved} {d : Body} {tail : Rows}

theorem a_normal (hx : x.val.ok = true) (hm : m.val.ok = true) (hp : Regular st prior v)
    (hq : q.val.ok = true) (hd : d.val.ok = true) (ht : tail.val.ok = true)
    (eq : w.val = Loop.update m.val (result "normal" v.val))
    (next : Exact cfg st cx (F.stat_switch_default_A_1_6 F.true_0 x w q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_5_6 m prior x q d tail) o := by
  have saved := choice hp eq
  have step := Execution.Derives.red_stat_switch_default_A_5 st st cx x m v w q tail d o saved next.run
  rw [Regular.identify hp] at step
  refine received (node_eq r949 (six hm hp.clean hx hq hd ht)) (by decide)
    (i := .stat_switch_default_A_5) rfl ?_ hp.state hp.value step ?_
  · rw [hp.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_default_A_5 after _ _ key old new value rest suffix list _ selected child =>
    obtain ⟨rfl,eqOut,rfl,rfl,rfl,rfl⟩ := fields6 (unwrap r949 code).2
    obtain ⟨rfl,rfl⟩ := Regular.recover hp eqOut
    rw [← saved] at selected
    rw [selected] at child
    exact next.unique child
  | red_stat_switch_default_A_5_abrupt after _ _ key old recd rest suffix list jumped _ =>
    have align := Report.read hp (s := after) (res := recd) (fields6 (unwrap r949 code).2).2.1
    rw [align.2] at jumped
    exact False.elim (((abrupt_iff hp).mp jumped) rfl)

theorem a_jump (hx : x.val.ok = true) (old : Sequence.Saved st.val m.val)
    (hp : Transfer st prior r) (hq : q.val.ok = true) (hd : d.val.ok = true)
    (ht : tail.val.ok = true) (final : o.val = done st.val (Sequence.fill m.val r)) :
    Exact cfg st cx (F.stat_switch_default_A_5_6 m prior x q d tail) o := by
  have jumped := (abrupt_iff hp.toReport).mpr hp.abrupt
  have step := Execution.Derives.red_stat_switch_default_A_5_abrupt (cfg := cfg) st st cx x m
    hp.record q tail d jumped hp.not_throw
  have wrote := Subtype.ext ((hp.write old).trans final.symm)
  rw [hp.identify,wrote] at step
  refine rule (node_eq r949 (six (old.normal.clean hp.state) hp.clean hx hq hd ht)) (by decide)
    (i := .stat_switch_default_A_5) rfl step ?_ ?_
  · intro term out code skip
    apply False.elim
    apply Sequence.intercepted skip
    rw [code,hp.actual]
    exact hp.caught
  intro term out code step
  cases step with
  | red_stat_switch_default_A_5 after _ _ _ _ v _ _ _ _ _ _ _ =>
    exact False.elim (hp.reject (s := after) (v := v) (fields6 (unwrap r949 code).2).2.1)
  | red_stat_switch_default_A_5_abrupt after _ _ _ _ recd _ _ _ _ _ =>
    obtain ⟨rfl,eqOut,_⟩ := fields6 (unwrap r949 code).2
    have align := hp.read (s := after) (res := recd) eqOut
    rw [align.1,align.2]
    exact wrote

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
