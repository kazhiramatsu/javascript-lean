import JPreservationSwitchDefaultFields
import JPreservationBranchExample

/-!
An omitted initializer enters the guard with an empty slot. An
omitted guard enters the body directly, while an explicit guard uses
the actual ToBoolean request, including its post-store.
JsPrettyRules.v 351–379 and JsCorrectness.v 3785–3794, 5835–5839.
-/
namespace JsProof.JSCert.Typed.Invariant.ForLoop
open Concrete Total Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

open Switch (Exact direct fields5 fields6)

variable {cfg : Input} {st next : St} {cx : Ctx} {o : Out}
variable {labs : Switch.Labels} {e : Branch.Expr} {p : Stmt} {m : Switch.Saved}
variable {guard change : E (.opt .t_expr)} {r : T}


attribute [local irreducible] JsProof.JSCert.Concrete.op

theorem false_receipt (s : St) :
    F.vret_2 s (F.value_prim_1 (F.prim_bool_1 F.false_0)) = Branch.receipt s false := by
  have same : F.false_0 = Branch.bit false := Subtype.ext (Switch.bit_val false)
  rw [same]
  rfl

theorem no_init : (@F.None_0 .t_expr).val = absent :=
  node_eq (k := "None") (xs := []) r69 rfl

theorem no_init_clean : (@F.None_0 .t_expr).val.ok = true :=
  no_init.symm ▸ (Source.clean (.none (a := .t_expr)))

theorem some_value (clean : e.val.ok = true) : (F.Some_1 e).val = present e.val :=
  node_eq r70 (single_ok clean)

theorem some_clean (clean : e.val.ok = true) : (F.Some_1 e).val.ok = true := by
  rw [some_value clean,present,T.ok]
  exact single_ok clean

theorem optional_inj {x : Branch.Expr} (ok : e.val.ok = true)
    (eq : F.Some_1 x = F.Some_1 e) : x = e :=
  Subtype.ext (single_present ((congrArg Subtype.val eq).trans (some_value ok)))

theorem begin_empty (hl : labs.val.ok = true)
    (hg : guard.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (step : Exact cfg st cx (F.stat_for_2_5 labs F.resvalue_empty_0 guard change p) o) :
    Exact cfg st cx (F.stat_for_5 labs F.None_0 guard change p) o := by
  refine direct (node_eq r920 (Catch.five_ok hl no_init_clean hg hc hp))
    (by decide) (i := .stat_for) rfl rfl (.red_stat_for_none _ _ _ _ _ _ _ step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_none _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,_,rfl,rfl,rfl⟩ := fields5 (unwrap r920 code).2
    exact step.unique child
  | red_stat_for_some =>
    have clash := (fields5 (unwrap r920 code).2).2.1
    exact False.elim (some_ne_none ((congrArg Subtype.val clash).trans no_init))

theorem unchecked (hl : labs.val.ok = true)
    (hm : m.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (step : Exact cfg st cx (F.stat_for_4_5 labs m F.None_0 change p) o) :
    Exact cfg st cx (F.stat_for_2_5 labs m F.None_0 change p) o := by
  refine direct (node_eq r922 (Catch.five_ok hl hm no_init_clean hc hp))
    (by decide) (i := .stat_for_2) rfl rfl (.red_stat_for_2_none _ _ _ _ _ _ _ step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_2_none _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,rfl,_,rfl,rfl⟩ := fields5 (unwrap r922 code).2
    exact step.unique child
  | red_stat_for_2_some =>
    have clash := (fields5 (unwrap r922 code).2).2.2.1
    exact False.elim (some_ne_none ((congrArg Subtype.val clash).trans no_init))

theorem tested {b : Bool} (hl : labs.val.ok = true)
    (hm : m.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (test : Branch.Test cfg st.val cx.val e.val next.val b)
    (step : Exact cfg st cx
      (F.stat_for_3_6 labs m e (Branch.receipt next b) change p) o) :
    Exact cfg st cx (F.stat_for_2_5 labs m (F.Some_1 e) change p) o := by
  have check := test.invoke (st := st) (cx := cx) (p := e) rfl rfl rfl
  refine direct (node_eq r922 (Catch.five_ok hl hm (some_clean test.source.clean) hc hp))
    (by decide) (i := .stat_for_2) rfl rfl
    (.red_stat_for_2_some _ _ _ _ _ _ _ _ _ check step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_2_none =>
    have clash := (fields5 (unwrap r922 code).2).2.2.1
    exact False.elim (none_ne_some ((congrArg Subtype.val clash).trans (some_value test.source.clean)))
  | red_stat_for_2_some _ _ _ _ cond _ _ _ receipt read child =>
    obtain ⟨rfl,rfl,same,rfl,rfl⟩ := fields5 (unwrap r922 code).2
    cases optional_inj test.source.clean same
    have returned : receipt = Branch.receipt next b :=
      Subtype.ext (((test.characterize rfl rfl rfl).mp read).trans
        (Branch.receipt_eq test.final b).symm)
    rw [returned] at child
    exact step.unique child

end JsProof.JSCert.Typed.Invariant.ForLoop
