import JSourceForSpinBody

/-! A present condition threads its resulting state into the body. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script
open Switch (Exact fields5 fields6)
open ForLoop (no_init no_init_clean)
variable {labs : E (.seq .t_label)} {p : E .t_stat} {guard change : E (.opt .t_expr)}
  {m slot : E .t_resvalue} {record : E .t_res} {prior : E .t_out} {r : T} {n : Nat}
open ForLoop (some_clean some_value optional_inj receipt_clean invert false_receipt reply_ok)
open Local (Evaluation)
variable {next : E .t_state} {atomExpr observed : T}

theorem Spin.active (hl : labs.val.ok = true) (hm : m.val.ok = true)
    (he : e.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (state : StateOK next.val)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_3_6 labs m e (Branch.receipt next true) change p) out)) :
    Control.Bounded cfg n (.stat next cx (F.stat_for_4_5 labs m (F.Some_1 e) change p) out) := by
  refine Spin.direct run (node_eq r923 (Switch.Defaults.six hl hm he (receipt_clean state true)
    hc hp)) (by decide) (tagged := .stat_for_3) rfl ?_
    ?_
  · rw [Branch.receipt_eq state]
    rfl
  intro term code step
  cases step with
  | red_stat_for_3_false =>
    rw [false_receipt] at code
    have same := (fields6 (unwrap r923 code).2).2.2.2.1
    cases (Branch.read_receipt ((congrArg Subtype.val same).trans
      (Branch.receipt_eq state true))).2
  | red_stat_for_3_not_false _ s _ _ _ _ value _ _ _ _ child =>
    obtain ⟨rfl,rfl,rfl,eq,rfl,rfl⟩ := fields6 (unwrap r923 code).2
    cases (invert state eq).1
    exact child

theorem Spin.tested {b : Bool} (hl : labs.val.ok = true)
    (hm : m.val.ok = true) (hc : change.val.ok = true) (hp : p.val.ok = true)
    (test : Branch.Test cfg st.val cx.val e.val next.val b)
    (run : Control.Bounded cfg (n+1) (.stat st cx (F.stat_for_2_5 labs m (F.Some_1 e) change p) out)) :
    Control.Bounded cfg n (.stat st cx (F.stat_for_3_6 labs m e (Branch.receipt next b) change p) out) := by
  refine Spin.direct run (node_eq r922 (Catch.five_ok hl hm (some_clean test.source.clean) hc hp))
    (by decide) (tagged := .stat_for_2) rfl rfl ?_
  intro term code rule
  cases rule with
  | red_stat_for_2_none =>
    have clash := (fields5 (unwrap r922 code).2).2.2.1
    exact False.elim (none_ne_some ((congrArg Subtype.val clash).trans (some_value test.source.clean)))
  | red_stat_for_2_some _ _ _ _ cond _ _ _ receipt read child =>
    obtain ⟨rfl,rfl,same,rfl,rfl⟩ := fields5 (unwrap r922 code).2
    cases optional_inj test.source.clean same
    have returned : receipt = Branch.receipt next b :=
      Subtype.ext (((test.characterize rfl rfl rfl).mp read.erase).trans
        (Branch.receipt_eq test.final b).symm)
    rw [returned] at child
    exact child

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Spin.active
#print axioms JsProof.JSCert.Source.Spin.tested
