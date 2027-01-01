import JPreservationSwitchFields

/-! Search the initial case list. A successful comparison turns
    control over to fall-through rather than testing the next key.
    JsPrettyRules.v 499–520 and JsInterpreter.v 2107–2118. -/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}

theorem search_end (hx : x.val.ok = true) (hm : m.val.ok = true)
    (endStep : Exact cfg st cx (F.stat_switch_nodefault_5_2 m F.nil_0) o) :
    Exact cfg st cx (F.stat_switch_nodefault_1_3 x m F.nil_0) o := by
  have empty : (@F.nil_0 .t_switchclause).val.ok = true :=
    nil_rows.symm ▸ (Source.nil (a := .t_switchclause)).clean
  refine direct (node_eq r954 (three_ok hx hm empty)) (by decide) (i := .stat_switch_nodefault_1)
    rfl rfl (.red_stat_switch_nodefault_1_nil _ _ _ _ _ endStep.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_1_nil _ _ key v _ child =>
    obtain ⟨rfl,rfl,_⟩ := fields3 (unwrap r954 code).2
    exact endStep.unique child
  | red_stat_switch_nodefault_1_cons _ _ k key v t rest _ _ _ _ =>
    exact False.elim (cons_ne_nil (e := k) (a := t) (q := rest) (fields3 (unwrap r954 code).2).2.2)

theorem search_more (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (read : KeyRead cfg st cx e y)
    (next : Exact cfg st cx (F.stat_switch_nodefault_2_5 (F.ret_2 st y) x m a q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_1_3 x m (cons e a q)) o := by
  have row := row_clean read.clean ha hq
  refine direct (node_eq r954 (three_ok hx hm row)) (by decide) (i := .stat_switch_nodefault_1)
    rfl rfl (.red_stat_switch_nodefault_1_cons _ _ _ _ _ _ _ _ _ read.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_1_nil _ _ key v _ _ =>
    exact False.elim (cons_ne_nil (e := e) (a := a) (q := q)
      (fields3 (unwrap r954 code).2).2.2.symm)
  | red_stat_switch_nodefault_1_cons _ _ k key v t rest _ res query child =>
    obtain ⟨rfl,rfl,same⟩ := fields3 (unwrap r954 code).2
    obtain ⟨rfl,rfl,rfl⟩ := cons_inj (f := k) (b := t) (r := rest) row same.symm
    cases read.unique query
    exact next.unique child

theorem search_test {b : Bool} (hs : StateOK st.val)
    (hx : x.val.ok = true) (hy : Value st.val y.val) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (agree : strictEq y.val x.val = b)
    (next : Exact cfg st cx (F.stat_switch_nodefault_3_5 (bit b) x m a q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_2_5 (F.ret_2 st y) x m a q) o := by
  have reply := ret_clean (x := y) hs hy
  have args := Catch.five_ok reply hx hm ha hq
  have computed := strict_test (x := y) (y := x) hy.clean hx
  rw [agree] at computed
  refine direct (node_eq r955 args) (by decide) (i := .stat_switch_nodefault_2) rfl ?_
    (.red_stat_switch_nodefault_2 _ _ _ _ _ _ _ _ _ _ computed.symm next.run) ?_
  · rw [ret_value hs hy]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_2 _ after _ b' key v saved body tail _ test child =>
    obtain ⟨eq,rfl,rfl,rfl,rfl⟩ := fields5 (unwrap r955 code).2
    obtain ⟨rfl,rfl⟩ := ret_inj (s := after) (x := y) (y := v) hs hy (congrArg Subtype.val eq)
    rw [test,computed] at child
    exact next.unique child

theorem search_miss (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_nodefault_1_3 x m q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_3_5 (bit false) x m a q) o := by
  refine direct (node_eq r956 (Catch.five_ok (bit_clean false) hx hm ha hq))
    (by decide) (i := .stat_switch_nodefault_3) rfl rfl
    (.red_stat_switch_nodefault_3_false _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_3_false _ _ key v tail body _ child =>
    obtain ⟨_,rfl,rfl,_,rfl⟩ := fields5 (unwrap r956 code).2
    exact next.unique child
  | red_stat_switch_nodefault_3_true =>
    exact False.elim (bit_distinct (fields5 (unwrap r956 code).2).1)

theorem search_hit (hx : x.val.ok = true) (hm : m.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true)
    (body : Exact cfg st cx (F.stat_block_1 a) prior)
    (next : Exact cfg st cx (F.stat_switch_nodefault_4_2 prior q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_3_5 (bit true) x m a q) o := by
  refine direct (node_eq r956 (Catch.five_ok (bit_clean true) hx hm ha hq))
    (by decide) (i := .stat_switch_nodefault_3) rfl rfl
    (.red_stat_switch_nodefault_3_true _ _ _ _ _ _ _ _ body.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_3_false =>
    exact False.elim (bit_distinct (fields5 (unwrap r956 code).2).1.symm)
  | red_stat_switch_nodefault_3_true _ _ list _ childOut tail key v child after =>
    obtain ⟨_,_,_,rfl,rfl⟩ := fields5 (unwrap r956 code).2
    rw [body.unique child] at after
    exact next.unique after

end JsProof.JSCert.Typed.Invariant.Switch
