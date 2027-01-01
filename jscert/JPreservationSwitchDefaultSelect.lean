import JPreservationSwitchDefaultFields

/-! Comparison and dispatch of the A selector use Strict Equality.
    Only the matching continuation executes the current list. -/
namespace JsProof.JSCert.Typed.Invariant.Switch.Defaults
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved} {d : Body} {tail : Rows}

theorem a_test {b : Bool} (hs : StateOK st.val)
    (hx : x.val.ok = true) (hy : Value st.val y.val) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (hd : d.val.ok = true)
    (ht : tail.val.ok = true) (agree : strictEq y.val x.val = b)
    (next : Exact cfg st cx (F.stat_switch_default_A_3_7 (bit b) x m a q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_2_7 (F.ret_2 st y) x m a q d tail) o := by
  have args := seven (ret_clean (x := y) hs hy) hx hm ha hq hd ht
  have computed := strict_test (x := y) (y := x) hy.clean hx
  rw [agree] at computed
  refine direct (node_eq r946 args) (by decide) (i := .stat_switch_default_A_2) rfl ?_
    (.red_stat_switch_default_A_2 _ _ _ _ _ _ _ _ _ _ _ _ computed.symm next.run) ?_
  · rw [ret_value hs hy]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_default_A_2 _ after _ b' key v saved body rest list suffix _ test child =>
    obtain ⟨eq,rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields7 (unwrap r946 code).2
    obtain ⟨rfl,rfl⟩ := ret_inj (s := after) (x := y) (y := v) hs hy (congrArg Subtype.val eq)
    rw [test,computed] at child
    exact next.unique child

theorem a_miss (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (hd : d.val.ok = true)
    (ht : tail.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_A_1_6 F.false_0 x m q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_3_7 (bit false) x m a q d tail) o := by
  refine direct (node_eq r947 (seven (bit_clean false) hx hm ha hq hd ht))
    (by decide) (i := .stat_switch_default_A_3) rfl rfl
    (.red_stat_switch_default_A_3_false _ _ _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_3_false _ _ key val rest body list suffix _ child =>
    obtain ⟨_,rfl,rfl,_,rfl,rfl,rfl⟩ := fields7 (unwrap r947 code).2
    exact next.unique child
  | red_stat_switch_default_A_3_true =>
    exact False.elim (bit_distinct (fields7 (unwrap r947 code).2).1)

theorem a_hit (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (hd : d.val.ok = true)
    (ht : tail.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_A_4_6 m x a q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_3_7 (bit true) x m a q d tail) o := by
  refine direct (node_eq r947 (seven (bit_clean true) hx hm ha hq hd ht))
    (by decide) (i := .stat_switch_default_A_3) rfl rfl
    (.red_stat_switch_default_A_3_true _ _ _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_3_false =>
    exact False.elim (bit_distinct (fields7 (unwrap r947 code).2).1.symm)
  | red_stat_switch_default_A_3_true _ _ key val rest body list suffix _ child =>
    obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields7 (unwrap r947 code).2
    exact next.unique child

theorem a_body (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (hd : d.val.ok = true)
    (ht : tail.val.ok = true)
    (body : Exact cfg st cx (F.stat_block_1 a) prior)
    (next : Exact cfg st cx (F.stat_switch_default_A_5_6 m prior x q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_4_6 m x a q d tail) o := by
  refine direct (node_eq r948 (six hm hx ha hq hd ht))
    (by decide) (i := .stat_switch_default_A_4) rfl rfl
    (.red_stat_switch_default_A_4 _ _ _ _ _ _ _ _ _ _ body.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_4 _ _ _ val list rest alt suffix _ key child after =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields6 (unwrap r948 code).2
    rw [body.unique child] at after
    exact next.unique after

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
