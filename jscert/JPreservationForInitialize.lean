import JPreservationForExpression
import JPreservationLocalDeclLaws

/-!
Both ways to initialize a for statement begin the test with an empty
completion slot in the state produced by initialization. For variable
declarations the empty normal result discharges the explicit condition
on the loop continuation.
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

open Local (Evaluation Declarations Items ending ending_eq)

theorem init_tail (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (h : Evaluation cfg st cx x next v)
    (step : Exact cfg next cx (F.stat_for_2_5 labs F.resvalue_empty_0 guard change p) o) :
    Exact cfg st cx (F.stat_for_1_5 labs (F.ret_2 next h.data) guard change p) o := by
  refine direct (node_eq r921 (Catch.five_ok hl (reply_ok h) hg hc hp))
    (by decide) (i := .stat_for_1) rfl
    (by rw [ret_value (w := h.data) h.final h.result]; rfl)
    (.red_stat_for_1 _ _ _ _ _ _ _ _ _ step.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_1 _ s _ _ _ _ _ _ _ child =>
    obtain ⟨rfl,receipt,rfl,rfl,rfl⟩ := fields5 (unwrap r921 code).2
    have store := (read_answer ((congrArg Subtype.val receipt).trans
      (ret_value (w := h.data) h.final h.result))).1
    cases (show s = next from Subtype.ext store)
    exact step.unique child

theorem start_expr (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (h : Evaluation cfg st cx x next v)
    (step : Exact cfg next cx (F.stat_for_2_5 labs F.resvalue_empty_0 guard change p) o) :
    Exact cfg st cx (F.stat_for_5 labs (F.Some_1 h.expr) guard change p) o := by
  have tail := init_tail hl hg hc hp h step
  refine direct (node_eq r920 (Catch.five_ok hl (some_clean h.source.clean) hg hc hp))
    (by decide) (i := .stat_for) rfl rfl
    (.red_stat_for_some _ _ _ _ _ _ _ _ _ h.run tail.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_none =>
    have clash := (fields5 (unwrap r920 code).2).2.1
    exact False.elim (none_ne_some ((congrArg Subtype.val clash).trans (some_value h.source.clean)))
  | red_stat_for_some _ _ _ _ _ _ _ _ receipt read child =>
    obtain ⟨rfl,same,rfl,rfl,rfl⟩ := fields5 (unwrap r920 code).2
    cases optional_inj (e := h.expr) h.source.clean same
    have eq : receipt = F.ret_2 next h.data := Subtype.ext
      ((h.force read rfl).trans (ret_value (w := h.data) h.final h.result).symm)
    rw [eq] at child
    exact tail.unique child

theorem declarations_tail (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (hs : StateOK next.val)
    (step : Exact cfg next cx (F.stat_for_2_5 labs F.resvalue_empty_0 guard change p) o) :
    Exact cfg st cx (F.stat_for_var_1_5 (ending next) labs guard change p) o := by
  have ready : Switch.Report next (ending next) (result "normal" emptyRV) :=
    ⟨hs,.normal .empty,ending_eq hs⟩
  have normal : Execution.normalCompletion F.res_empty_0 := by
    have empty : F.res_empty_0.val = result "normal" emptyRV := compute_eq r469 rfl rfl
    unfold Execution.normalCompletion
    rw [empty]
    rfl
  refine Switch.rule (node_eq r931 (Catch.five_ok ready.clean hl hg hc hp))
    (by decide) (i := .stat_for_var_1) rfl
    (.red_stat_for_var_1 _ _ _ _ _ _ _ _ _ normal step.run) ?_ ?_
  · intro term out code byp
    exact False.elim (Sequence.cannot_skip byp (by rw [code,ready.actual]; rfl) hs .empty)
  intro term out code rule
  cases rule with
  | red_stat_for_var_1 _ s _ res _ _ _ _ _ _ child =>
    obtain ⟨receipt,rfl,rfl,rfl,rfl⟩ := fields5 (unwrap r931 code).2
    cases (ready.read (s := s) (res := res) receipt).1
    exact step.unique child

theorem declarations {items : Items} (hl : labs.val.ok = true) (hg : guard.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (h : Declarations cfg st cx items next)
    (step : Exact cfg next cx (F.stat_for_2_5 labs F.resvalue_empty_0 guard change p) o) :
    Exact cfg st cx (F.stat_for_var_5 labs items guard change p) o := by
  have tail := declarations_tail (st := st) hl hg hc hp h.final step
  refine direct (node_eq r930 (Catch.five_ok hl h.syntaxOK.clean hg hc hp))
    (by decide) (i := .stat_for_var) rfl rfl
    (.red_stat_for_var _ _ _ _ _ _ _ _ _ h.proof.run tail.run) ?_
  intro term out code rule
  cases rule with
  | red_stat_for_var _ _ _ _ _ _ _ _ _ read child =>
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := fields5 (unwrap r930 code).2
    rw [h.proof.unique read] at child
    exact tail.unique child

end JsProof.JSCert.Typed.Invariant.ForLoop
