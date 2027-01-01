import JPreservationForBody

/-!
JsPrettyRules.v 395–412. A normal body, or a continue addressed to this
loop, must visit the update. A break addressed to this loop uses
ForLoop.consume instead. An absent update performs no extra read.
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

variable {record : E .t_res}

theorem no_break (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (hr : record.val.ok = true)
    (miss : F.res_type_1 record ≠ F.restype_break_0 ∨ ¬ holds (F.res_label_in_2 record labs))
    (step : Exact cfg st cx (F.stat_for_7_6 labs m guard change p record) o) :
    Exact cfg st cx (F.stat_for_6_6 labs m guard change p record) o := by
  refine direct (node_eq r926 (Switch.Defaults.six hl hm hg hc hp hr))
    (by decide) (i := .stat_for_6) rfl rfl
    (.red_stat_for_6_not_break _ _ _ _ _ _ _ _ _ miss step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_6_break _ _ _ _ _ _ _ _ hit =>
    obtain ⟨rfl,_,_,_,_,rfl⟩ := fields6 (unwrap r926 code).2
    exact False.elim (miss.elim (fun h => h hit.1) (fun h => h hit.2))
  | red_stat_for_6_not_break _ _ _ _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := fields6 (unwrap r926 code).2
    exact step.unique child

theorem progress (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (hr : record.val.ok = true)
    (hit : F.res_type_1 record = F.restype_normal_0 ∨
      F.res_type_1 record = F.restype_continue_0 ∧ holds (F.res_label_in_2 record labs))
    (step : Exact cfg st cx (F.stat_for_8_5 labs m guard change p) o) :
    Exact cfg st cx (F.stat_for_7_6 labs m guard change p record) o := by
  refine direct (node_eq r927 (Switch.Defaults.six hl hm hg hc hp hr))
    (by decide) (i := .stat_for_7) rfl rfl
    (.red_stat_for_7_continue _ _ _ _ _ _ _ _ _ hit step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_7_abort _ _ _ _ _ _ _ _ abrupt miss =>
    obtain ⟨rfl,_,_,_,_,rfl⟩ := fields6 (unwrap r927 code).2
    rcases hit with normal | skip
    · exact False.elim (abrupt normal)
    · exact False.elim (miss.elim (fun h => h skip.1) (fun h => h skip.2))
  | red_stat_for_7_continue _ _ _ _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,_⟩ := fields6 (unwrap r927 code).2
    exact step.unique child

theorem no_update (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (hg : guard.val.ok = true) (hp : p.val.ok = true)
    (step : Exact cfg st cx (F.stat_for_2_5 labs m guard F.None_0 p) o) :
    Exact cfg st cx (F.stat_for_8_5 labs m guard F.None_0 p) o := by
  refine direct (node_eq r928 (Catch.five_ok hl hm hg no_init_clean hp))
    (by decide) (i := .stat_for_8) rfl rfl (.red_stat_for_8_none _ _ _ _ _ _ _ step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_8_none _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,_,rfl⟩ := fields5 (unwrap r928 code).2
    exact step.unique child
  | red_stat_for_8_some =>
    have clash := (fields5 (unwrap r928 code).2).2.2.2.1
    exact False.elim (some_ne_none ((congrArg Subtype.val clash).trans no_init))

end JsProof.JSCert.Typed.Invariant.ForLoop
