import JPreservationSwitchReport

/-! Automatic propagation applies on the first selected clause,
    before any nonempty value can have accumulated. For later clauses
    the explicit normal and abrupt rules in JsPrettyRules.v:534–543
    use the saved slot. Execution rules also test the result type. -/
namespace JsProof.JSCert.Typed.Invariant.Switch
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : St} {cx : Ctx} {p : Ext} {o u : Out}
variable {e : Key} {x y : Val} {a : Body} {q : Rows} {m : Saved} {prior : Out}
variable {r : T} {v w : Saved}

theorem bypass (actual : Transfer st o r) {k : String} {xs : List T} {i : Tag}
    (shape : p.val = .node k xs) (nz : k ≠ "") (head : tag k = i)
    (ok : xs.all T.ok = true)
    (seen : outAt (.node k xs) = present o.val)
    (free : caught (.node k xs) = false) (safe : k ≠ "stat_try_1" ∧ k ≠ "stat_for_5")
    (never : ∀ {z : Ext} {u : Out}, z.val = .node k xs → Clause cfg i st cx z u → False) :
    Exact cfg st cx p o := by
  have valid : p.val.ok = true := by rw [shape,T.ok]; exact ok
  refine rule shape nz head
    (Sequence.propagate cfg st cx valid actual.state actual.result actual.actual actual.abrupt
      (by rw [shape,seen]) (by rw [shape,free]) (by rw [shape]; exact safe))
    (fun eq skip => Subtype.ext (skip.selected (by rw [eq,seen])))
    (fun eq h => False.elim (never eq h))

theorem first_normal (hp : Regular st prior v) (hq : q.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_nodefault_5_2 v q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_4_2 prior q) o := by
  have d := Execution.Derives.red_stat_switch_nodefault_4 st st cx v q o next.run
  rw [Regular.identify hp] at d
  refine received (node_eq r957 (both_ok hp.clean hq)) (by decide)
    (i := .stat_switch_nodefault_4) rfl ?_ hp.state hp.value d ?_
  · rw [hp.actual]
    rfl
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_4 _ after _ prev rest _ child =>
    obtain ⟨eq,rfl⟩ := fields2 (unwrap r957 code).2
    obtain ⟨rfl,rfl⟩ := Regular.recover hp eq
    exact next.unique child

theorem first_jump (hp : Transfer st prior r) (hq : q.val.ok = true) :
    Exact cfg st cx (F.stat_switch_nodefault_4_2 prior q) prior := by
  have ok := both_ok hp.clean hq
  refine bypass hp (node_eq r957 ok) (by decide) (i := .stat_switch_nodefault_4)
    rfl ok rfl rfl (by decide) ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_4 _ after _ prev rest _ _ =>
    exact hp.reject (s := after) (v := prev) (fields2 (unwrap r957 code).2).1

theorem fall_end (hp : Regular st o m) :
    Exact cfg st cx (F.stat_switch_nodefault_5_2 m F.nil_0) o := by
  have empty : (@F.nil_0 .t_switchclause).val.ok = true :=
    nil_rows.symm ▸ (Source.nil (a := .t_switchclause)).clean
  have d := Execution.Derives.red_stat_switch_nodefault_5_nil (cfg := cfg) st cx m
  rw [Regular.identify hp] at d
  refine direct (node_eq r958 (both_ok (hp.value.clean hp.state) empty)) (by decide)
    (i := .stat_switch_nodefault_5) rfl rfl d ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_5_nil _ _ prev =>
    obtain ⟨rfl,_⟩ := fields2 (unwrap r958 code).2
    exact Regular.identify hp
  | red_stat_switch_nodefault_5_cons _ _ list _ _ rest prev key _ _ =>
    exact False.elim (cons_ne_nil (e := key) (a := list) (q := rest)
      (fields2 (unwrap r958 code).2).2)

theorem fall_next (hm : m.val.ok = true) (he : e.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true)
    (body : Exact cfg st cx (F.stat_block_1 a) prior)
    (next : Exact cfg st cx (F.stat_switch_nodefault_6_3 m prior q) o) :
    Exact cfg st cx (F.stat_switch_nodefault_5_2 m (cons e a q)) o := by
  have row := row_clean he ha hq
  refine direct (node_eq r958 (both_ok hm row)) (by decide) (i := .stat_switch_nodefault_5)
    rfl rfl (.red_stat_switch_nodefault_5_cons _ _ _ _ _ _ _ _ body.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_nodefault_5_nil =>
    exact False.elim (cons_ne_nil (e := e) (a := a) (q := q)
      (fields2 (unwrap r958 code).2).2.symm)
  | red_stat_switch_nodefault_5_cons _ _ list _ _ rest prev key child after =>
    obtain ⟨rfl,eq⟩ := fields2 (unwrap r958 code).2
    obtain ⟨_,rfl,rfl⟩ := cons_inj (f := key) (b := list) (r := rest) row eq.symm
    rw [body.unique child] at after
    exact next.unique after

end JsProof.JSCert.Typed.Invariant.Switch
