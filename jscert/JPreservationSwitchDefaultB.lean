import JPreservationSwitchDefaultFields

/-!
Search after default. The B_1_nil rule receives the *remaining*
suffix. In particular, a miss at the end passes no later clauses
to default. This is an observable detail of the source semantics.
JsPrettyRules.v 598–624 and JsInterpreter.v 2125–2136.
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

theorem b_end (hx : x.val.ok = true) (hm : m.val.ok = true) (hd : d.val.ok = true)
    (endStep : Exact cfg st cx (F.stat_switch_default_5_4 x m d F.nil_0) o) :
    Exact cfg st cx (F.stat_switch_default_B_1_4 x m d F.nil_0) o := by
  refine direct (node_eq r950 (Catch.four_ok hx hm hd noRows)) (by decide)
    (i := .stat_switch_default_B_1) rfl rfl
    (.red_stat_switch_default_B_1_nil _ _ _ _ _ _ endStep.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_B_1_nil _ _ key v list _ child =>
    obtain ⟨rfl,rfl,rfl,_⟩ := fields4 (unwrap r950 code).2
    exact endStep.unique child
  | red_stat_switch_default_B_1_cons _ _ k _ _ _ t _ rest _ _ _ =>
    exact False.elim (cons_ne_nil (e := k) (a := t) (q := rest)
      (fields4 (unwrap r950 code).2).2.2.2)

theorem b_more (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hd : d.val.ok = true) (hq : q.val.ok = true)
    (read : KeyRead cfg st cx e y)
    (next : Exact cfg st cx (F.stat_switch_default_B_2_6 (F.ret_2 st y) x m a d q) o) :
    Exact cfg st cx (F.stat_switch_default_B_1_4 x m d (cons e a q)) o := by
  have row := row_clean read.clean ha hq
  refine direct (node_eq r950 (Catch.four_ok hx hm hd row)) (by decide)
    (i := .stat_switch_default_B_1) rfl rfl
    (.red_stat_switch_default_B_1_cons _ _ _ _ _ _ _ _ _ _ read.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_B_1_nil =>
    exact False.elim (cons_ne_nil (e := e) (a := a) (q := q)
      (fields4 (unwrap r950 code).2).2.2.2.symm)
  | red_stat_switch_default_B_1_cons _ _ k _ key v t list rest res query child =>
    obtain ⟨rfl,rfl,rfl,same⟩ := fields4 (unwrap r950 code).2
    obtain ⟨rfl,rfl,rfl⟩ := cons_inj (f := k) (b := t) (r := rest) row same.symm
    cases read.unique query
    exact next.unique child

theorem b_test {b : Bool} (hs : StateOK st.val)
    (hx : x.val.ok = true) (hy : Value st.val y.val) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hd : d.val.ok = true) (hq : q.val.ok = true)
    (agree : strictEq y.val x.val = b)
    (next : Exact cfg st cx (F.stat_switch_default_B_3_6 (bit b) x m a d q) o) :
    Exact cfg st cx (F.stat_switch_default_B_2_6 (F.ret_2 st y) x m a d q) o := by
  have args := six (ret_clean (x := y) hs hy) hx hm ha hd hq
  have computed := strict_test (x := y) (y := x) hy.clean hx
  rw [agree] at computed
  refine direct (node_eq r951 args) (by decide) (i := .stat_switch_default_B_2) rfl ?_
    (.red_stat_switch_default_B_2 _ _ _ _ _ _ _ _ _ _ _ computed.symm next.run) ?_
  · rw [ret_value hs hy]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_default_B_2 after _ _ b' key v saved body tail list _ test child =>
    obtain ⟨eq,rfl,rfl,rfl,rfl,rfl⟩ := fields6 (unwrap r951 code).2
    obtain ⟨rfl,rfl⟩ := ret_inj (s := after) (x := y) (y := v) hs hy (congrArg Subtype.val eq)
    rw [test,computed] at child
    exact next.unique child

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
