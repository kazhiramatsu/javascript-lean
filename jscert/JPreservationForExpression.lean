import JPreservationForAdvance
import JPreservationLocalStatement

/-!
The initializer and increment are general GetValue evaluations. Each
may change state, and the value itself is discarded. The increment
continuation in JsPrettyRules.v 419 uses vret, unlike the initializer
in line 360. A typed value is already in canonical form, so applying
the extra conversion cannot obscure the stored result.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Switch (Exact direct fields5 fields6)
variable {cfg : Input} {st next : St} {cx : Ctx} {o prior : Out}
variable {labs : Switch.Labels} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r x v : T}

open Local (Evaluation)

theorem reply_ok (h : Evaluation cfg st cx x next v) :
    (F.ret_2 next h.data).val.ok = true := by
  rw [ret_value (w := h.data) h.final h.result]
  exact answer_ok h.final (by rw [Shape.canonical h.data.property]; exact h.result)

theorem vret (h : Evaluation cfg st cx x next v) :
    F.vret_2 next h.data = F.ret_2 next h.data := by
  apply Subtype.ext
  change op {} "vret" [next.val,v] = _
  rw [compute_eq (v := answer next.val (asVal v)) r1018 (both_ok h.final.clean h.result.clean) rfl,
    Value_asVal h.result]
  exact (ret_value (w := h.data) h.final h.result).symm

theorem increment_tail (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (h : Evaluation cfg st cx x next v)
    (step : Exact cfg next cx (F.stat_for_2_5 labs m guard (F.Some_1 h.expr) p) o) :
    Exact cfg st cx (F.stat_for_9_6 labs m guard h.expr (F.ret_2 next h.data) p) o := by
  have run := Execution.Derives.red_stat_for_9 st next cx labs m h.data guard h.expr p o step.run
  rw [vret h] at run
  refine direct (node_eq r929 (Switch.Defaults.six hl hm hg h.source.clean (reply_ok h) hp))
    (by decide) (i := .stat_for_9) rfl
    (by rw [ret_value (w := h.data) h.final h.result]; rfl) run ?_
  intro term out code rule
  cases rule with
  | red_stat_for_9 _ s _ _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,rfl,receipt,rfl⟩ := fields6 (unwrap r929 code).2
    have store := (Branch.read_vret ((congrArg Subtype.val receipt).trans
      (ret_value (w := h.data) h.final h.result))).1
    cases (show s = next from Subtype.ext store)
    exact step.unique child

theorem increment (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (h : Evaluation cfg st cx x next v)
    (step : Exact cfg next cx (F.stat_for_2_5 labs m guard (F.Some_1 h.expr) p) o) :
    Exact cfg st cx (F.stat_for_8_5 labs m guard (F.Some_1 h.expr) p) o := by
  have tail := increment_tail hl hm hg hp h step
  refine direct (node_eq r928 (Catch.five_ok hl hm hg (some_clean h.source.clean) hp))
    (by decide) (i := .stat_for_8) rfl rfl
    (.red_stat_for_8_some _ _ _ _ _ _ _ _ _ h.run tail.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_8_none =>
    have clash := (fields5 (unwrap r928 code).2).2.2.2.1
    exact False.elim (none_ne_some ((congrArg Subtype.val clash).trans (some_value h.source.clean)))
  | red_stat_for_8_some _ _ _ _ _ _ _ _ receipt read child =>
    obtain ⟨rfl,rfl,rfl,same,rfl⟩ := fields5 (unwrap r928 code).2
    cases optional_inj (e := h.expr) h.source.clean same
    have eq : receipt = F.ret_2 next h.data := Subtype.ext
      ((h.force read rfl).trans (ret_value (w := h.data) h.final h.result).symm)
    rw [eq] at child
    exact tail.unique child

end JsProof.JSCert.Typed.Invariant.ForLoop
