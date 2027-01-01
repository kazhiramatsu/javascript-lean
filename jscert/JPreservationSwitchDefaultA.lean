import JPreservationSwitchDefaultFields

/-!
Search before default (A). Once a selector is found, the found
flag prevents every further case-selector evaluation. Reaching
default with the flag unset starts the B search.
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

theorem a_found (hx : x.val.ok = true) (hm : m.val.ok = true)
    (hd : d.val.ok = true) (ht : tail.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_5_4 x m d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_1_6 F.true_0 x m F.nil_0 d tail) o := by
  refine direct (node_eq r945 (six (bit_clean true) hx hm noRows hd ht)) (by decide)
    (i := .stat_switch_default_A_1) rfl rfl
    (.red_stat_switch_default_A_1_nil_true _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_1_nil_true _ _ key val list rest _ child =>
    obtain ⟨_,rfl,rfl,_,rfl,rfl⟩ := fields6 (unwrap r945 code).2
    exact next.unique child
  | red_stat_switch_default_A_1_nil_false | red_stat_switch_default_A_1_cons_false =>
    exact False.elim (bit_distinct (fields6 (unwrap r945 code).2).1.symm)
  | red_stat_switch_default_A_1_cons_true _ _ k _ _ _ a _ q _ _ =>
    exact False.elim (cons_ne_nil (e := k) (a := a) (q := q)
      (fields6 (unwrap r945 code).2).2.2.2.1)

theorem a_absent (hx : x.val.ok = true) (hm : m.val.ok = true)
    (hd : d.val.ok = true) (ht : tail.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_B_1_4 x m d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_1_6 F.false_0 x m F.nil_0 d tail) o := by
  refine direct (node_eq r945 (six (bit_clean false) hx hm noRows hd ht)) (by decide)
    (i := .stat_switch_default_A_1) rfl rfl
    (.red_stat_switch_default_A_1_nil_false _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_1_nil_false _ _ key val list rest _ child =>
    obtain ⟨_,rfl,rfl,_,rfl,rfl⟩ := fields6 (unwrap r945 code).2
    exact next.unique child
  | red_stat_switch_default_A_1_nil_true | red_stat_switch_default_A_1_cons_true =>
    exact False.elim (bit_distinct (fields6 (unwrap r945 code).2).1)
  | red_stat_switch_default_A_1_cons_false _ _ k _ _ a _ q _ _ _ _ _ =>
    exact False.elim (cons_ne_nil (e := k) (a := a) (q := q)
      (fields6 (unwrap r945 code).2).2.2.2.1)

theorem a_follow (hx : x.val.ok = true) (hm : m.val.ok = true) (he : e.val.ok = true)
    (ha : a.val.ok = true) (hq : q.val.ok = true) (hd : d.val.ok = true)
    (ht : tail.val.ok = true)
    (next : Exact cfg st cx (F.stat_switch_default_A_4_6 m x a q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_1_6 F.true_0 x m (cons e a q) d tail) o := by
  have row := row_clean he ha hq
  refine direct (node_eq r945 (six (bit_clean true) hx hm row hd ht)) (by decide)
    (i := .stat_switch_default_A_1) rfl rfl
    (.red_stat_switch_default_A_1_cons_true _ _ _ _ _ _ _ _ _ _ next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_1_nil_true =>
    exact False.elim (cons_ne_nil (e := e) (a := a) (q := q)
      (fields6 (unwrap r945 code).2).2.2.2.1.symm)
  | red_stat_switch_default_A_1_nil_false | red_stat_switch_default_A_1_cons_false =>
    exact False.elim (bit_distinct (fields6 (unwrap r945 code).2).1.symm)
  | red_stat_switch_default_A_1_cons_true _ _ k _ key v t list rest suffix child =>
    obtain ⟨_,rfl,rfl,eq,rfl,rfl⟩ := fields6 (unwrap r945 code).2
    obtain ⟨_,rfl,rfl⟩ := cons_inj (f := k) (b := t) (r := rest) row eq.symm
    exact next.unique child

theorem a_more (hx : x.val.ok = true) (hm : m.val.ok = true) (ha : a.val.ok = true)
    (hq : q.val.ok = true) (hd : d.val.ok = true) (ht : tail.val.ok = true)
    (read : KeyRead cfg st cx e y)
    (next : Exact cfg st cx
      (F.stat_switch_default_A_2_7 (F.ret_2 st y) x m a q d tail) o) :
    Exact cfg st cx (F.stat_switch_default_A_1_6 F.false_0 x m (cons e a q) d tail) o := by
  have row := row_clean read.clean ha hq
  refine direct (node_eq r945 (six (bit_clean false) hx hm row hd ht)) (by decide)
    (i := .stat_switch_default_A_1) rfl rfl
    (.red_stat_switch_default_A_1_cons_false _ _ _ _ _ _ _ _ _ _ _ read.run next.run) ?_
  intro term out code step
  cases step with
  | red_stat_switch_default_A_1_nil_false =>
    exact False.elim (cons_ne_nil (e := e) (a := a) (q := q)
      (fields6 (unwrap r945 code).2).2.2.2.1.symm)
  | red_stat_switch_default_A_1_nil_true | red_stat_switch_default_A_1_cons_true =>
    exact False.elim (bit_distinct (fields6 (unwrap r945 code).2).1)
  | red_stat_switch_default_A_1_cons_false _ _ k key v t list rest suffix _ _ query child =>
    obtain ⟨_,rfl,rfl,eq,rfl,rfl⟩ := fields6 (unwrap r945 code).2
    obtain ⟨rfl,rfl,rfl⟩ := cons_inj (f := k) (b := t) (r := rest) row eq.symm
    rw [read.unique query] at child
    exact next.unique child

end JsProof.JSCert.Typed.Invariant.Switch.Defaults
