import JPreservationSwitchDefaultB

/-! A matching B clause skips the default. The remaining suffix
    then runs without any further selector evaluations. -/
namespace JsProof.JSCert.Typed.Invariant.Switch.Defaults
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved} {d : Body} {tail : Rows}

theorem b_miss (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hd : d.val.ok = true) (hq : q.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_B_1_4 x m d q) o) :
    Exact cfg st cx (F.stat_switch_default_B_3_6 (bit false) x m a d q) o := by
  refine direct (node_eq r952 (six (bit_clean false) hx hm ha hd hq))
    (by decide) (i := .stat_switch_default_B_3) rfl rfl
    (.red_stat_switch_default_B_3_false _ _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_B_3_false _ _ key val rest body list _ child =>
    obtain ⟨_,rfl,rfl,_,rfl,rfl⟩ := fields6 (unwrap r952 code).2
    exact next.unique child
  | red_stat_switch_default_B_3_true =>
    exact False.elim (bit_distinct (fields6 (unwrap r952 code).2).1)

theorem b_hit (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hd : d.val.ok = true) (hq : q.val.ok = true)
    (body : Exact cfg st cx (F.stat_block_1 a) prior)
    (next : Exact cfg st cx (F.stat_switch_default_B_4_3 prior d q) o) :
    Exact cfg st cx (F.stat_switch_default_B_3_6 (bit true) x m a d q) o := by
  refine direct (node_eq r952 (six (bit_clean true) hx hm ha hd hq))
    (by decide) (i := .stat_switch_default_B_3) rfl rfl
    (.red_stat_switch_default_B_3_true _ _ _ _ _ _ _ _ _ body.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_B_3_false =>
    exact False.elim (bit_distinct (fields6 (unwrap r952 code).2).1.symm)
  | red_stat_switch_default_B_3_true _ _ _ _ list rest alt _ _ child after =>
    obtain ⟨_,_,_,rfl,rfl,rfl⟩ := fields6 (unwrap r952 code).2
    rw [body.unique child] at after
    exact next.unique after

theorem b_normal (hp : Regular st prior v) (hd : d.val.ok = true) (hq : q.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_7_2 v q) o) :
    Exact cfg st cx (F.stat_switch_default_B_4_3 prior d q) o := by
  have action := Execution.Derives.red_stat_switch_default_B_4 st st cx v q d o next.run
  rw [Regular.identify hp] at action
  refine received (node_eq r953 (three_ok hp.clean hd hq)) (by decide)
    (i := .stat_switch_default_B_4) rfl ?_ hp.state hp.value action ?_
  · rw [hp.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_default_B_4 after _ _ prev rest _ _ child =>
    obtain ⟨eq,_,rfl⟩ := fields3 (unwrap r953 code).2
    obtain ⟨rfl,rfl⟩ := Regular.recover hp eq
    exact next.unique child

theorem b_jump (hp : Transfer st prior r) (hd : d.val.ok = true) (hq : q.val.ok = true) :
    Exact cfg st cx (F.stat_switch_default_B_4_3 prior d q) prior := by
  have ok := three_ok hp.clean hd hq
  refine bypass hp (node_eq r953 ok) (by decide) (i := .stat_switch_default_B_4)
    rfl ok rfl rfl (by decide) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_B_4 after _ _ prev _ _ _ _ =>
    exact hp.reject (s := after) (v := prev) (fields3 (unwrap r953 code).2).1

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
