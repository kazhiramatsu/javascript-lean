import JPreservationSwitchSearch
import JPreservationSwitchFinish
import JPreservationSwitchMerge

/-! CaseBlockEvaluation starts with the empty slot in the JSCert
    relation. It is followed by interception of a matching break.
    The presence of a default clause is decided by the raw syntax. -/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {labs : Labels} {sb : E .t_switchbody} {before after : Rows}

theorem dispatch (read : KeyRead cfg st cx e x)
    (hl : labs.val.ok = true) (body : sb.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_1_3 (F.ret_2 st x) labs sb) o) :
    Exact cfg st cx (F.stat_switch_3 labs e sb) o := by
  refine direct (node_eq r938 (three_ok hl read.clean body)) (by decide)
    (i := .stat_switch) rfl rfl (.red_stat_switch _ _ _ _ _ _ _ read.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch _ _ selector _ clauses tags _ chosen child =>
    obtain ⟨rfl,rfl,rfl⟩ := fields3 (unwrap r938 code).2
    rw [read.unique chosen] at child
    exact next.unique child

theorem plain_body (hq : q.val.ok = true) :
    (F.switchbody_nodefault_1 q).val = .node "switchbody_nodefault" [q.val] :=
  node_eq r990 (single_ok hq)

theorem default_body (ha : before.val.ok = true) (hb : a.val.ok = true)
    (hc : after.val.ok = true) : (F.switchbody_withdefault_3 before a after).val =
      .node "switchbody_withdefault" [before.val,a.val,after.val] :=
  node_eq r991 (three_ok ha hb hc)

theorem plain_begin (hs : StateOK st.val) (hx : Value st.val x.val)
    (hl : labs.val.ok = true) (hq : q.val.ok = true)
    (search : Exact cfg st cx (F.stat_switch_nodefault_1_3 x F.resvalue_empty_0 q) prior)
    (finish : Exact cfg st cx (F.stat_switch_2_2 prior labs) o) :
    Exact cfg st cx (F.stat_switch_1_3 (F.ret_2 st x) labs (F.switchbody_nodefault_1 q)) o := by
  have body : (F.switchbody_nodefault_1 q).val.ok = true := by
    rw [plain_body hq,T.ok]
    exact single_ok hq
  refine direct (node_eq r939 (three_ok (ret_clean hs hx) hl body)) (by decide)
    (i := .stat_switch_1) rfl ?_
    (.red_stat_switch_1_nodefault _ _ _ _ _ _ _ _ search.run finish.run) ?_
  · rw [ret_value hs hx]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_1_nodefault s _ _ key _ _ rows tags data child =>
    obtain ⟨eq,rfl,same⟩ := fields3 (unwrap r939 code).2
    obtain ⟨rfl,rfl⟩ := ret_inj (s := s) (x := x) (y := key) hs hx (congrArg Subtype.val eq)
    have item := singleton (unwrap r990 ((congrArg Subtype.val same).trans (plain_body hq))).2
    cases (Subtype.ext item : rows = q)
    rw [search.unique data] at child
    exact finish.unique child
  | red_stat_switch_1_default =>
    have same := (fields3 (unwrap r939 code).2).2.2
    have bad := (unwrap r991 ((congrArg Subtype.val same).trans (plain_body hq))).1
    exact False.elim ((by decide : "switchbody_withdefault" ≠ "switchbody_nodefault") bad)

theorem default_begin (hs : StateOK st.val) (hx : Value st.val x.val)
    (hl : labs.val.ok = true) (ha : before.val.ok = true) (hb : a.val.ok = true)
    (hc : after.val.ok = true)
    (search : Exact cfg st cx
      (F.stat_switch_default_A_1_6 F.false_0 x F.resvalue_empty_0 before a after) prior)
    (finish : Exact cfg st cx (F.stat_switch_2_2 prior labs) o) :
    Exact cfg st cx (F.stat_switch_1_3 (F.ret_2 st x) labs
      (F.switchbody_withdefault_3 before a after)) o := by
  have body : (F.switchbody_withdefault_3 before a after).val.ok = true := by
    rw [default_body ha hb hc,T.ok]
    exact three_ok ha hb hc
  refine direct (node_eq r939 (three_ok (ret_clean hs hx) hl body)) (by decide)
    (i := .stat_switch_1) rfl ?_
    (.red_stat_switch_1_default _ _ _ _ _ _ _ _ _ _ search.run finish.run) ?_
  · rw [ret_value hs hx]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_1_nodefault =>
    have same := (fields3 (unwrap r939 code).2).2.2
    have bad := (unwrap r990 ((congrArg Subtype.val same).trans (default_body ha hb hc))).1
    exact False.elim ((by decide : "switchbody_nodefault" ≠ "switchbody_withdefault") bad)
  | red_stat_switch_1_default s _ _ _ _ key front back list tags data child =>
    obtain ⟨eq,rfl,same⟩ := fields3 (unwrap r939 code).2
    obtain ⟨rfl,rfl⟩ := ret_inj (s := s) (x := x) (y := key) hs hx (congrArg Subtype.val eq)
    obtain ⟨rfl,rfl,rfl⟩ := fields3
      (unwrap r991 ((congrArg Subtype.val same).trans (default_body ha hb hc))).2
    rw [search.unique data] at child
    exact finish.unique child

theorem effect {cmd : Stmt} {r : T} (src : Source .t_stat cmd.val)
    (hc : Context st.val cx.val) (run : Exact cfg st cx cmd o) (result : Report st o r) :
    Effect cfg st.val cx.val cmd.val st.val r := by
  refine ⟨result.state,hc,src,cmd.property,result.state,st.property,.refl _,result.result,
    Runs.adjust run.run rfl rfl rfl result.actual,?_⟩
  intro out actual
  obtain ⟨z,eq,executed⟩ := Runs.project (s := st) (c := cx) (e := cmd) actual
  exact eq.symm.trans ((congrArg Subtype.val (run.unique executed)).trans result.actual)

end JsProof.JSCert.Typed.Invariant.Switch
