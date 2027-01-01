import JPreservationSwitchEntry

/-!
The second half of a case block with default uses its own terminal
rules, including the no-match branch entering the default arm. The
intermediate result is used directly for the first selected body.
See JsPrettyRules.v 621–643 and JsInterpreter.v 2098–2105.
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

theorem first_normal (hp : Regular st prior v) (hq : q.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_7_2 v q) o) :
    Exact cfg st cx (F.stat_switch_default_6_2 prior q) o := by
  have d := Execution.Derives.red_stat_switch_default_6 st st cx o v q next.run
  rw [Regular.identify hp] at d
  refine received (node_eq r942 (both_ok hp.clean hq)) (by decide)
    (i := .stat_switch_default_6) rfl ?_ hp.state hp.value d ?_
  · rw [hp.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_default_6 after _ _ _ prev rest child =>
    obtain ⟨eq,rfl⟩ := fields2 (unwrap r942 code).2
    obtain ⟨rfl,rfl⟩ := Regular.recover hp eq
    exact next.unique child

theorem first_jump (hp : Transfer st prior r) (hq : q.val.ok = true) :
    Exact cfg st cx (F.stat_switch_default_6_2 prior q) prior := by
  have ok := both_ok hp.clean hq
  refine bypass hp (node_eq r942 ok) (by decide) (i := .stat_switch_default_6)
    rfl ok rfl rfl (by decide) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_6 after _ _ _ prev rest _ =>
    exact hp.reject (s := after) (v := prev) (fields2 (unwrap r942 code).2).1

theorem fall_end (hp : Regular st o m) :
    Exact cfg st cx (F.stat_switch_default_7_2 m F.nil_0) o := by
  have empty : (@F.nil_0 .t_switchclause).val.ok = true :=
    nil_rows.symm ▸ (Source.nil (a := .t_switchclause)).clean
  have d := Execution.Derives.red_stat_switch_default_7_nil (cfg := cfg) st cx m
  rw [Regular.identify hp] at d
  refine direct (node_eq r943 (both_ok (hp.value.clean hp.state) empty)) (by decide)
    (i := .stat_switch_default_7) rfl rfl d ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_7_nil _ _ prev =>
    obtain ⟨rfl,_⟩ := fields2 (unwrap r943 code).2
    exact Regular.identify hp
  | red_stat_switch_default_7_cons _ _ list prev _ _ rest key _ _ =>
    exact False.elim (cons_ne_nil (e := key) (a := list) (q := rest)
      (fields2 (unwrap r943 code).2).2)

theorem fall_next (hm : m.val.ok = true) (he : e.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true)
    (body : Exact cfg st cx (F.stat_block_1 a) prior)
    (next : Exact cfg st cx (F.stat_switch_default_8_3 m prior q) o) :
    Exact cfg st cx (F.stat_switch_default_7_2 m (cons e a q)) o := by
  have row := row_clean he ha hq
  refine direct (node_eq r943 (both_ok hm row)) (by decide) (i := .stat_switch_default_7)
    rfl rfl (.red_stat_switch_default_7_cons _ _ _ _ _ _ _ _ body.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_7_nil =>
    exact False.elim (cons_ne_nil (e := e) (a := a) (q := q)
      (fields2 (unwrap r943 code).2).2.symm)
  | red_stat_switch_default_7_cons _ _ list prev _ _ rest key child after =>
    obtain ⟨rfl,eq⟩ := fields2 (unwrap r943 code).2
    obtain ⟨_,rfl,rfl⟩ := cons_inj (f := key) (b := list) (r := rest) row eq.symm
    rw [body.unique child] at after
    exact next.unique after

theorem enter (hx : x.val.ok = true) (hm : m.val.ok = true)
    (hd : d.val.ok = true) (hq : q.val.ok = true)
    (body : Exact cfg st cx (F.stat_block_1 d) prior)
    (next : Exact cfg st cx (F.stat_switch_default_6_2 prior q) o) :
    Exact cfg st cx (F.stat_switch_default_5_4 x m d q) o := by
  refine direct (node_eq r941 (Catch.four_ok hx hm hd hq)) (by decide)
    (i := .stat_switch_default_5) rfl rfl
    (.red_stat_switch_default_5 _ _ _ _ _ _ _ _ body.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_5 _ _ _ _ list _ _ rest child after =>
    obtain ⟨_,_,rfl,rfl⟩ := fields4 (unwrap r941 code).2
    rw [body.unique child] at after
    exact next.unique after

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
