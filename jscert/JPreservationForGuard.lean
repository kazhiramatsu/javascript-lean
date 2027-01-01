import JPreservationForStart

/-!
The ToBoolean reply determines the branch. Both the zero-round case
and the entered-body case keep the store returned by the test.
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

theorem receipt_clean (state : StateOK next.val) (b : Bool) :
    (Branch.receipt next b).val.ok = true :=
  (Branch.receipt_eq state b).symm ▸ Branch.answer_flag state b

theorem invert {b : Bool} {x : Switch.Val}
    (hs : StateOK next.val) (eq : F.vret_2 st x = Branch.receipt next b) :
    st = next ∧ x.val = flag b := by
  have raw := (congrArg Subtype.val eq).trans (Branch.receipt_eq hs b)
  obtain ⟨state,value⟩ := Branch.read_vret raw
  exact ⟨Subtype.ext state,Branch.read_bool_exact value⟩

theorem idle (hl : labs.val.ok = true) (he : e.val.ok = true)
    (hc : change.val.ok = true) (hp : p.val.ok = true)
    (report : Switch.Regular next o m) :
    Exact cfg st cx (F.stat_for_3_6 labs m e (Branch.receipt next false) change p) o := by
  have rule := Execution.Derives.red_stat_for_3_false (cfg := cfg) st next cx labs m e change p
  rw [false_receipt,Switch.Regular.identify report] at rule
  have ready := report.value.clean report.state
  refine direct (node_eq r923 (Switch.Defaults.six hl ready he (receipt_clean report.state false)
    hc hp)) (by decide) (i := .stat_for_3) rfl ?_ rule ?_
  · rw [Branch.receipt_eq report.state]
    rfl
  intro term out code step
  cases step with
  | red_stat_for_3_false _ s _ _ _ _ _ _ =>
    rw [false_receipt] at code
    obtain ⟨_,rfl,_,eq,_,_⟩ := fields6 (unwrap r923 code).2
    obtain rfl := Subtype.ext (Branch.read_receipt ((congrArg Subtype.val eq).trans
      (Branch.receipt_eq report.state false))).1
    exact Switch.Regular.identify report
  | red_stat_for_3_not_false _ s _ _ _ _ value _ _ _ ne _ =>
    have same := (fields6 (unwrap r923 code).2).2.2.2.1
    have eq := (invert report.state same).2
    have raw : (F.value_prim_1 (F.prim_bool_1 F.false_0)).val = flag false := by
      have b : F.false_0 = Branch.bit false := Subtype.ext (Switch.bit_val false)
      rw [b]
      exact Branch.to_value false
    exact False.elim (ne (Subtype.ext (eq.trans raw.symm)))

theorem active (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (he : e.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (state : StateOK next.val)
    (body : Exact cfg next cx (F.stat_for_4_5 labs m (F.Some_1 e) change p) o) :
    Exact cfg st cx (F.stat_for_3_6 labs m e (Branch.receipt next true) change p) o := by
  have distinct : F.value_prim_1 (F.prim_bool_1 (Branch.bit true)) ≠
      F.value_prim_1 (F.prim_bool_1 F.false_0) := by
    intro same
    have b : F.false_0 = Branch.bit false := Subtype.ext (Switch.bit_val false)
    rw [b] at same
    have bad := (Branch.to_value true).symm.trans
      ((congrArg Subtype.val same).trans (Branch.to_value false))
    cases bad
  refine direct (node_eq r923 (Switch.Defaults.six hl hm he (receipt_clean state true)
    hc hp)) (by decide) (i := .stat_for_3) rfl ?_
    (.red_stat_for_3_not_false _ _ _ _ _ _ _ _ _ _ distinct body.run) ?_
  · rw [Branch.receipt_eq state]
    rfl
  intro term out code step
  cases step with
  | red_stat_for_3_false =>
    rw [false_receipt] at code
    have same := (fields6 (unwrap r923 code).2).2.2.2.1
    cases (Branch.read_receipt ((congrArg Subtype.val same).trans
      (Branch.receipt_eq state true))).2
  | red_stat_for_3_not_false _ s _ _ _ _ value _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,eq,rfl,rfl⟩ := fields6 (unwrap r923 code).2
    cases (invert state eq).1
    exact body.unique child

end JsProof.JSCert.Typed.Invariant.ForLoop
